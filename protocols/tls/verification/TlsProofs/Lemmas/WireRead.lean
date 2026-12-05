import FictionetProtoTls
import TlsProofs.Lemmas.Record
import TlsProofs.Lemmas.Ciphertext13

/-! # Reading TLS structures with `wire::Reader`

`protocols/tls/src/tls/wire.rs` reads every variable-size TLS structure
field by field with a `Reader`: a position and an end in the structure's
bytes. This file says what the translated reader primitives give, in terms
of the octets left to the reader (`win`), and relates them to the
presentation-language grammar of RFC 8446 section 3 in `TlsProtoSpec`:

* `span_spec`, `byte_spec`, `number_spec`, `rest_spec`: the primitives.
* `vector_sound`, `vector_complete`: a length of `w` octets and the octets
  it counts are a `Tls.vec` of the body; the span read is the body.
* `Sound` and `Complete`: what a reader of one grammar's values does,
  from any well-formed reader. A sound reader's value is, at the front of
  what is left, a valid encoding of a spec value related to it; a complete
  reader reads every valid encoding at the front of what is left.

Every theorem is about the Aeneas translation of `wire.rs` and `tls.rs`. -/

open Aeneas Aeneas.Std Result fictionet_proto_tls
open TlsRecord

namespace TlsWireRead

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

abbrev Rd := tls.wire.Reader

/-- A reader whose position and end lie inside its bytes. -/
def Wf (r : Rd) : Prop := r.at.val ≤ r.end.val ∧ r.end.val ≤ r.bytes.val.length

/-- The octets of `l` from position `a` up to `b`. -/
def seg (l : List U8) (a b : Nat) : List U8 := (l.drop a).take (b - a)

/-- The octets left to the reader. -/
def win (r : Rd) : List U8 := seg r.bytes.val r.at.val r.end.val

/-- `r'` is `r` moved `k` octets on: same bytes, same end. -/
def Moved (r r' : Rd) (k : Nat) : Prop :=
  r'.bytes = r.bytes ∧ r'.end = r.end ∧ r'.at.val = r.at.val + k

theorem seg_length (l : List U8) (a b : Nat) (hb : b ≤ l.length) :
    (seg l a b).length = b - a := by
  simp only [seg, List.length_take, List.length_drop]; omega

theorem win_length (r : Rd) (h : Wf r) : (win r).length = r.end.val - r.at.val :=
  seg_length _ _ _ h.2

theorem take_drop_congr {l : List U8} {x x' y y' : Nat} (h1 : x = x') (h2 : y = y') :
    (l.drop y).take x = (l.drop y').take x' := by subst h1; subst h2; rfl

theorem take_win (r : Rd) (k : Nat) (hk : r.at.val + k ≤ r.end.val) :
    (win r).take k = seg r.bytes.val r.at.val (r.at.val + k) := by
  simp only [win, seg, List.take_take]
  apply take_drop_congr <;> omega

theorem drop_win (r : Rd) (k : Nat) :
    (win r).drop k = seg r.bytes.val (r.at.val + k) r.end.val := by
  simp only [win, seg, List.drop_take, List.drop_drop]
  apply take_drop_congr <;> omega

theorem seg_append (l : List U8) {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    seg l a b ++ seg l b c = seg l a c := by
  simp only [seg]
  have hc : c - a = (b - a) + (c - b) := by omega
  rw [hc, List.take_add, List.drop_drop]
  congr 3; omega

theorem moved_refl (r : Rd) : Moved r r 0 := ⟨rfl, rfl, by omega⟩

theorem moved_trans {r r1 r2 : Rd} {a b : Nat} (h1 : Moved r r1 a) (h2 : Moved r1 r2 b) :
    Moved r r2 (a + b) := by
  obtain ⟨b1, e1, a1⟩ := h1; obtain ⟨b2, e2, a2⟩ := h2
  exact ⟨b2.trans b1, e2.trans e1, by omega⟩

theorem win_moved {r r' : Rd} {k : Nat} (h : Moved r r' k) : win r' = (win r).drop k := by
  obtain ⟨hb, he, ha⟩ := h
  rw [drop_win]; simp only [win, hb, he, ha]

theorem wf_moved {r r' : Rd} {k : Nat} (hw : Wf r) (h : Moved r r' k)
    (hk : k ≤ (win r).length) : Wf r' := by
  obtain ⟨hb, he, ha⟩ := h
  have hl := win_length r hw
  have he' : r'.end.val = r.end.val := by rw [he]
  have hbl : r'.bytes.val.length = r.bytes.val.length := by rw [hb]
  obtain ⟨hw1, hw2⟩ := hw
  constructor <;> omega

theorem length_moved {r r' : Rd} {k : Nat} (hw : Wf r) (h : Moved r r' k)
    (hk : k ≤ (win r).length) : (win r').length = (win r).length - k := by
  rw [win_moved h, List.length_drop]

/-- What two moves take, one after the other. -/
theorem take_moved {r r1 : Rd} {a : Nat} (h : Moved r r1 a) (ha : a ≤ (win r).length) (b : Nat) :
    (win r).take (a + b) = (win r).take a ++ (win r1).take b := by
  rw [List.take_add, win_moved h]

theorem win_get (r : Rd) (hw : Wf r) (i : Nat) (hi : i < (win r).length) :
    (win r)[i]! = r.bytes.val[r.at.val + i]! := by
  rw [win_length r hw] at hi
  simp only [win, seg, List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  simp [show i < r.end.val - r.at.val from hi]

/-! ## Numbers in network byte order -/

/-- The big-endian number of `l`, after `acc`. -/
def beOf (acc : Nat) (l : List U8) : Nat := l.foldl (fun a b => a * 256 + b.val) acc

theorem beOf_append (acc : Nat) (l : List U8) (b : U8) :
    beOf acc (l ++ [b]) = beOf acc l * 256 + b.val := by
  simp [beOf, List.foldl_append]

theorem beOf_lt (l : List U8) : beOf 0 l < 256 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [beOf]
  | append_singleton l b ih =>
    rw [beOf_append, List.length_append, List.length_singleton, Nat.pow_succ]
    have := b.hBounds
    simp only [UScalarTy.numBits] at this
    have : b.val < 256 := by omega
    omega

/-- `be (w + 1)` of `n * 256 + b` is `be w n`, then `b`. -/
theorem be_succ (w n b : Nat) (hb : b < 256) :
    Tls.be (w + 1) (n * 256 + b) = Tls.be w n ++ [UInt8.ofNat b] := by
  unfold Tls.be
  rw [List.range_succ_eq_map, List.reverse_cons, List.map_append, ← List.map_reverse,
    List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    have h1 : (n * 256 + b) / 256 = n := by omega
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ i) 256, ← Nat.div_div_eq_div_mul, h1]
  · simp only [List.map_cons, List.map_nil, Nat.pow_zero, Nat.div_one]
    congr 2; omega

theorem be_beOf (l : List U8) : Tls.be l.length (beOf 0 l) = octs l := by
  induction l using List.reverseRecOn with
  | nil => simp [Tls.be, beOf, octs]
  | append_singleton l b ih =>
    have hb := b.hBounds
    simp only [UScalarTy.numBits] at hb
    rw [beOf_append, List.length_append, List.length_singleton, be_succ _ _ _ (by omega), ih,
      octs_append]
    simp [octs, ofNat_oct]

theorem beNat_append (xs : Tls.Bytes) (x : UInt8) :
    Tls.beNat (xs ++ [x]) = Tls.beNat xs * 256 + x.toNat := by
  simp [Tls.beNat, List.foldl_append]

theorem beNat_be (w n : Nat) (h : n < 256 ^ w) : Tls.beNat (Tls.be w n) = n := by
  induction w generalizing n with
  | zero => simp at h; subst h; simp [Tls.be, Tls.beNat]
  | succ w ih =>
    have hn : n = (n / 256) * 256 + n % 256 := by omega
    rw [hn, be_succ _ _ _ (Nat.mod_lt _ (by omega)), beNat_append,
      ih _ (by rw [Nat.pow_succ] at h; omega)]
    simp [UInt8.toNat_ofNat]
    try omega

theorem beNat_octs (l : List U8) : Tls.beNat (octs l) = beOf 0 l := by
  rw [← be_beOf, beNat_be _ _ (beOf_lt l)]

/-- The octets of a length field give its number. -/
theorem beOf_of_be (l : List U8) (n : Nat) (h : octs l = Tls.be l.length n)
    (hn : n < 256 ^ l.length) : beOf 0 l = n := by
  rw [← beNat_octs, h, beNat_be _ _ hn]

theorem be_length (w n : Nat) : (Tls.be w n).length = w := by simp [Tls.be]

/-! ## The primitives -/

theorem span_spec (r : Rd) (n : Usize) (hw : Wf r) :
    tls.wire.Reader.span r n ⦃ out r' =>
      if (win r).length < n.val then out = .Err .Cut ∧ r' = r
      else out = .Ok { start := r.at, «end» := r'.at } ∧ Moved r r' n.val ⦄ := by
  refine WP.spec_mono (TlsCiphertext13.span_spec r n hw.1) ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  rw [win_length r hw]
  split_ifs at h ⊢ with hc
  · exact h
  · obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1, h3, h4, h2⟩

theorem left_val (r : Rd) (hw : Wf r) :
    (core.num.Usize.saturating_sub r.end r.at).val = (win r).length := by
  rw [TlsCiphertext13.usize_saturating_sub_val, win_length r hw]

theorem byte_spec (r : Rd) (hw : Wf r) :
    tls.wire.Reader.byte r ⦃ out r' =>
      if (win r).length < 1 then out = .Err .Cut ∧ r' = r
      else out = .Ok (win r)[0]! ∧ Moved r r' 1 ⦄ := by
  have hl := left_val r hw
  have hb := r.bytes.property
  unfold tls.wire.Reader.byte tls.wire.Reader.left
  simp only [bind_ok]
  by_cases hc : (win r).length < 1
  · have h0 : core.num.Usize.saturating_sub r.end r.at = 0#usize := by
      apply UScalar.eq_of_val_eq; rw [hl]; show (win r).length = 0; omega
    simp only [h0, ↓reduceIte, hc, WP.spec_ok, WP.uncurry'_pair, and_self]
  · have h0 : ¬ core.num.Usize.saturating_sub r.end r.at = 0#usize := by
      intro e; have := congrArg UScalar.val e; rw [hl] at this
      have h00 : (0#usize).val = 0 := rfl
      omega
    have hlt : r.at.val < r.bytes.val.length := by
      have := win_length r hw; have := hw.1; have := hw.2; omega
    simp only [h0, ↓reduceIte, hc]
    step as ⟨x, hx⟩
    step as ⟨a1, ha1⟩
    try simp only [WP.spec_ok, WP.uncurry'_pair]
    refine ⟨?_, rfl, rfl, by simp [ha1]⟩
    rw [hx, win_get r hw 0 (by omega), Nat.add_zero]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt]

theorem rest_spec (r : Rd) (hw : Wf r) :
    tls.wire.Reader.rest r ⦃ s r' =>
      s = { start := r.at, «end» := r.end } ∧ Moved r r' (win r).length ⦄ := by
  unfold tls.wire.Reader.rest
  simp only [WP.spec_ok, WP.uncurry'_pair]
  have hl := win_length r hw
  have := hw.1
  refine ⟨by simp, by simp, by simp, ?_⟩
  show r.end.val = r.at.val + (win r).length
  omega

theorem lt_of_digit (x b P : Nat) (h1 : x * 256 + 256 ≤ P) (h2 : b < 256) : x * 256 + b < P := by
  omega

/-- The loop of `number`: from `at` to `i`, each octet after the value. -/
theorem number_loop_spec (self : Rd) (i : Usize) (hi : i.val ≤ self.bytes.val.length) :
    ∀ (n : Nat) (value : U64) (at' : Usize) (k : Nat), i.val - at'.val = n → at'.val ≤ i.val →
      k + n ≤ 8 → value.val < 256 ^ k →
      tls.wire.Reader.number_loop self i value at' ⦃ s a e v =>
        s = self.bytes ∧ a = self.at ∧ e = self.end ∧
        v.val = beOf value.val (seg self.bytes.val at'.val i.val) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro value at' k hn hle hk hv
    rw [tls.wire.Reader.number_loop]
    have : ¬ at' < i := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair, true_and]
    have : seg self.bytes.val at'.val i.val = [] := by simp [seg]; omega
    rw [this]; rfl
  | succ n ih =>
    intro value at' k hn hle hk hv
    rw [tls.wire.Reader.number_loop]
    have hlt : at' < i := by scalar_tac
    have hlt2 : at'.val < self.bytes.val.length := by
      have : at'.val < i.val := by scalar_tac
      omega
    have hb := self.bytes.property
    simp only [hlt, ↓reduceIte]
    step as ⟨i1, hi1, hi1b⟩
    step as ⟨i2, hi2⟩
    simp only [lift, bind_ok]
    step as ⟨a1, ha1⟩
    have hk8 : k + 1 ≤ 8 := by omega
    have hpow : 256 ^ (k + 1) ≤ 18446744073709551616 := by
      calc 256 ^ (k + 1) ≤ 256 ^ 8 := Nat.pow_le_pow_right (by omega) hk8
        _ = 18446744073709551616 := by norm_num
    have hv256 : value.val * 256 < 256 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    have hshift : i1.val = value.val * 256 := by
      rw [hi1]
      simp only [Nat.shiftLeft_eq]
      norm_num [U64.size, U64.numBits]
      omega
    have hi2b : i2.val < 256 := by
      have := i2.hBounds; simp only [UScalarTy.numBits] at this; omega
    have hv1 : (i1 ||| core.convert.num.FromU64U8.from i2).val = value.val * 256 + i2.val := by
      rw [UScalar.val_or, hshift, core.convert.num.FromU64U8.from_val_eq]
      have h := Nat.shiftLeft_add_eq_or_of_lt (b := i2.val) (i := 8) (by norm_num; try omega) value.val
      have e8 : value.val <<< 8 = value.val * 256 := by simp only [Nat.shiftLeft_eq]; try norm_num
      rw [e8] at h
      exact h.symm
    have hv256' : value.val * 256 + 256 ≤ 256 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    have hbound : (i1 ||| core.convert.num.FromU64U8.from i2).val < 256 ^ (k + 1) := by
      calc (i1 ||| core.convert.num.FromU64U8.from i2).val = value.val * 256 + i2.val := hv1
        _ < 256 ^ (k + 1) := lt_of_digit _ _ _ hv256' hi2b
    refine WP.spec_mono (ih (i1 ||| core.convert.num.FromU64U8.from i2) a1 (k + 1)
      (by omega) (by scalar_tac) (by omega) hbound) ?_
    rintro ⟨s, a, e, v⟩ h
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨h1, h2, h3, ?_⟩
    have hs : seg self.bytes.val at'.val i.val =
        self.bytes.val[at'.val]! :: seg self.bytes.val (at'.val + 1) i.val := by
      simp only [seg]
      rw [show i.val - at'.val = (i.val - (at'.val + 1)) + 1 by omega,
        List.drop_eq_getElem_cons hlt2, List.take_succ_cons]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt2]
    rw [h4, hv1, ha1, hs]
    simp only [beOf, List.foldl_cons]
    rw [hi2]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt2]

/-- `number`: fewer than `w` octets left refuse `Cut`, the reader unchanged;
else the first `w` octets as a big-endian number, the reader past them. -/
theorem number_spec (r : Rd) (w : Usize) (hw : Wf r) (h8 : w.val ≤ 8) :
    tls.wire.Reader.number r w ⦃ out r' =>
      if (win r).length < w.val then out = .Err .Cut ∧ r' = r
      else (∃ v, out = .Ok v ∧ v.val = beOf 0 ((win r).take w.val)) ∧ Moved r r' w.val ∧
        beOf 0 ((win r).take w.val) < 256 ^ w.val ⦄ := by
  have hw1 := hw.1
  have hw2 := hw.2
  unfold tls.wire.Reader.number
  step with span_spec r w hw as ⟨out, r1, h1⟩
  by_cases hc : (win r).length < w.val
  · simp only [hc, ↓reduceIte] at h1 ⊢
    obtain ⟨rfl, rfl⟩ := h1
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · simp only [hc, ↓reduceIte] at h1 ⊢
    obtain ⟨rfl, hm⟩ := h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hl := win_length r hw
    have hend : r1.at.val ≤ r1.bytes.val.length := by
      obtain ⟨hb, he, ha⟩ := hm; rw [hb, ha]; have := hw.1; have := hw.2; omega
    step with number_loop_spec r1 r1.at hend (r1.at.val - r.at.val) 0#u64 r.at 0
      (by rfl) (by obtain ⟨-, -, ha⟩ := hm; omega) (by obtain ⟨-, -, ha⟩ := hm; omega)
      (by simp) as ⟨s, a, e, v, hs, ha, he, hv⟩
    try simp only [WP.spec_ok, WP.uncurry'_pair]
    have hlen : ((win r).take w.val).length = w.val := by rw [List.length_take]; omega
    have hlt := beOf_lt ((win r).take w.val)
    rw [hlen] at hlt
    refine ⟨⟨v, rfl, ?_⟩, ?_, hlt⟩
    · obtain ⟨hb, he', ha'⟩ := hm
      have : seg r1.bytes.val r.at.val r1.at.val = (win r).take w.val := by
        rw [take_win r w.val (by omega), hb, ha']
      rw [hv, this]
    · obtain ⟨hb, he', ha'⟩ := hm
      rw [hs, ha, he]
      exact ⟨hb, he', ha'⟩

#print axioms number_spec

theorem usize_bits : 32 ≤ UScalarTy.Usize.numBits ∧ UScalarTy.Usize.numBits ≤ 64 := by
  simp only [UScalarTy.numBits]
  rcases System.Platform.numBits_eq with h | h <;> omega

theorem cast_u64_val (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  have hx := x.hBounds
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  calc x.val < 2 ^ UScalarTy.Usize.numBits := hx
    _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) usize_bits.2

theorem cast_usize_val (x : U64) (h : x.val < 2 ^ 32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  calc x.val < 2 ^ 32 := h
    _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega) usize_bits.1

theorem cast_u16_val (x : U64) (h : x.val < 2 ^ 16) : (UScalar.cast .U16 x).val = x.val := by
  simp only [UScalar.cast_val_eq, UScalarTy.numBits]; omega

theorem cast_u32_val (x : U64) (h : x.val < 2 ^ 32) : (UScalar.cast .U32 x).val = x.val := by
  simp only [UScalar.cast_val_eq, UScalarTy.numBits]; omega

theorem pow_le_24 (w : Nat) (h : w ≤ 3) : 256 ^ w ≤ 2 ^ 24 :=
  calc 256 ^ w ≤ 256 ^ 3 := Nat.pow_le_pow_right (by omega) h
    _ = 2 ^ 24 := by norm_num

/-- `vector`: a length of `w` octets, then the span of that many. -/
theorem vector_spec (r : Rd) (w : Usize) (hw : Wf r) (h3 : w.val ≤ 3) :
    tls.wire.Reader.vector r w ⦃ out r' =>
      if (win r).length < w.val then out = .Err .Cut ∧ r' = r
      else if (win r).length - w.val < beOf 0 ((win r).take w.val) then
        out = .Err .Cut ∧ Moved r r' w.val
      else ∃ s, out = .Ok s ∧ s.start.val = r.at.val + w.val ∧ s.end = r'.at ∧
        Moved r r' (w.val + beOf 0 ((win r).take w.val)) ⦄ := by
  have hw1 := hw.1
  have hw2 := hw.2
  have hl := win_length r hw
  unfold tls.wire.Reader.vector
  step with number_spec r w hw (by omega) as ⟨out, r1, h1⟩
  by_cases hc : (win r).length < w.val
  · simp only [hc, ↓reduceIte] at h1 ⊢
    obtain ⟨rfl, rfl⟩ := h1
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · simp only [hc, ↓reduceIte] at h1 ⊢
    obtain ⟨⟨v, rfl, hv⟩, hm, hlt⟩ := h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hwf1 : Wf r1 := wf_moved hw hm (by omega)
    have hl1 := left_val r1 hwf1
    have hl1' : (win r1).length = (win r).length - w.val := length_moved hw hm (by omega)
    have h24 := pow_le_24 w.val h3
    have hcast : (UScalar.cast .U64 (core.num.Usize.saturating_sub r1.end r1.at)).val =
        (win r).length - w.val := by rw [cast_u64_val, hl1, hl1']
    unfold tls.wire.Reader.left
    simp only [bind_ok, lift]
    by_cases hc2 : (win r).length - w.val < beOf 0 ((win r).take w.val)
    · have hgt : v > UScalar.cast .U64 (core.num.Usize.saturating_sub r1.end r1.at) := by
        show (UScalar.cast .U64 (core.num.Usize.saturating_sub r1.end r1.at)).val < v.val
        omega
      simp only [hgt, ↓reduceIte, hc2, WP.spec_ok, WP.uncurry'_pair, true_and]
      exact hm
    · have hgt : ¬ v > UScalar.cast .U64 (core.num.Usize.saturating_sub r1.end r1.at) := by
        show ¬ (UScalar.cast .U64 (core.num.Usize.saturating_sub r1.end r1.at)).val < v.val
        omega
      simp only [hgt, ↓reduceIte, hc2]
      have hn : (UScalar.cast .Usize v).val = v.val := cast_usize_val v (by omega)
      step with span_spec r1 (UScalar.cast .Usize v) hwf1 as ⟨out2, r2, h2⟩
      have hc3 : ¬ (win r1).length < (UScalar.cast .Usize v).val := by omega
      simp only [hc3, ↓reduceIte] at h2
      obtain ⟨rfl, hm2⟩ := h2
      refine ⟨_, rfl, ?_, rfl, ?_⟩
      · obtain ⟨-, -, ha⟩ := hm; exact ha
      · have := moved_trans hm hm2
        rw [hn, hv] at this
        exact this

/-- The octets a vector's length field and body take: with `n` the number
the first `w` octets give, the first `w + n` octets left are `be w n` and
the `n` octets after the length. -/
theorem vec_front (l : List U8) (w : Nat) (hl : w + beOf 0 (l.take w) ≤ l.length) :
    octs (l.take (w + beOf 0 (l.take w))) =
      Tls.be w (beOf 0 (l.take w)) ++ octs ((l.drop w).take (beOf 0 (l.take w))) := by
  rw [List.take_add, octs_append]
  have hlen : (l.take w).length = w := by rw [List.length_take]; omega
  have hb := be_beOf (l.take w)
  rw [hlen] at hb
  rw [hb]

/-- The other way: octets that start with a length field of `w` octets and
that many octets give that length. -/
theorem vec_back (l pre tail : List U8) (w : Nat) (body : Tls.Bytes) (hl : l = pre ++ tail)
    (hpre : octs pre = Tls.be w body.length ++ body) (hb : body.length < 256 ^ w) :
    beOf 0 (l.take w) = body.length ∧ w + body.length = pre.length ∧
      octs ((l.drop w).take body.length) = body := by
  have hlen : pre.length = w + body.length := by
    have := congrArg List.length hpre
    simp only [octs_length, List.length_append, be_length] at this; exact this
  have htake : octs (l.take w) = Tls.be w body.length := by
    rw [hl, List.take_append_of_le_length (by omega)]
    have : octs pre = octs (pre.take w) ++ octs (pre.drop w) := by
      rw [← octs_append, List.take_append_drop]
    rw [this] at hpre
    exact List.append_inj_left' hpre (by simp [be_length]; omega)
  have hlw : (l.take w).length = w := by
    rw [List.length_take, hl, List.length_append]; omega
  refine ⟨?_, hlen.symm, ?_⟩
  · apply beOf_of_be
    · rw [hlw]; exact htake
    · rw [hlw]; exact hb
  · rw [hl, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    have : octs pre = octs (pre.take w) ++ octs (pre.drop w) := by
      rw [← octs_append, List.take_append_drop]
    rw [this] at hpre
    have hd := List.append_inj_right' hpre (by simp [be_length]; omega)
    rw [List.take_of_length_le (by rw [List.length_drop]; omega)]
    exact hd

/-! ## Readers of one grammar -/

/-- What a sound reader gives from `r`: it moves on by at most what is
left, and a value it reads is, at the front of what was left, a valid
encoding of a spec value with `P`, related to it by `rel`. -/
def SoundPost {T α : Type} (g : Tls.Grammar α) (P : α → Prop) (rel : List U8 → T → α → Prop)
    (r : Rd) (out : core.result.Result T tls.Error) (r' : Rd) : Prop :=
  ∃ k, k ≤ (win r).length ∧ Moved r r' k ∧
    ∀ v, out = .Ok v → ∃ x, g.Parses (octs ((win r).take k)) x ∧ P x ∧ rel r.bytes.val v x

/-- A reader of `T` meets grammar `g` (soundness), from every well-formed
reader. -/
def Sound {T α : Type} (f : Rd → Result (core.result.Result T tls.Error × Rd))
    (g : Tls.Grammar α) (P : α → Prop) (rel : List U8 → T → α → Prop) : Prop :=
  ∀ r, Wf r → f r ⦃ out r' => SoundPost g P rel r out r' ⦄

/-- What a complete reader gives on a valid encoding: a value related to
the spec value, the reader past the encoding. -/
def CompletePost {T α : Type} (rel : List U8 → T → α → Prop) (r : Rd) (n : Nat) (x : α)
    (out : core.result.Result T tls.Error) (r' : Rd) : Prop :=
  ∃ v, out = .Ok v ∧ Moved r r' n ∧ rel r.bytes.val v x

/-- A reader of `T` meets grammar `g` (completeness): when what is left
starts with a valid encoding of a spec value with `Q`, it reads a value
related to it and moves past the encoding. -/
def Complete {T α : Type} (f : Rd → Result (core.result.Result T tls.Error × Rd))
    (g : Tls.Grammar α) (Q : α → Prop) (rel : List U8 → T → α → Prop) : Prop :=
  ∀ r, Wf r → ∀ (pre tail : List U8) (x : α), win r = pre ++ tail → g.Parses (octs pre) x → Q x →
    f r ⦃ out r' => CompletePost rel r pre.length x out r' ⦄

/-- The spec's octets at a span. -/
def spanIs (bytes : List U8) (s : fictionet_codec.parse.Span) (x : Tls.Bytes) : Prop :=
  octs (seg bytes s.start.val s.end.val) = x

/-- The span `vector` gives covers the octets after the length. -/
theorem seg_vector (r r' : Rd) (w n : Nat) (s : fictionet_codec.parse.Span) (hw : Wf r)
    (hs : s.start.val = r.at.val + w) (he : s.end = r'.at) (hm : Moved r r' (w + n))
    (hk : w + n ≤ (win r).length) :
    seg r.bytes.val s.start.val s.end.val = ((win r).drop w).take n := by
  obtain ⟨-, -, ha⟩ := hm
  rw [he, hs, ha, drop_win]
  have hl := win_length r hw
  simp only [seg, List.take_take]
  apply take_drop_congr <;> omega

theorem lenWidth_255 : Tls.lenWidth 255 = 1 := by decide
theorem lenWidth_8 : Tls.lenWidth (2 ^ 8 - 1) = 1 := by decide
theorem lenWidth_16 : Tls.lenWidth (2 ^ 16 - 1) = 2 := by decide
theorem lenWidth_16m2 : Tls.lenWidth (2 ^ 16 - 2) = 2 := by decide
theorem lenWidth_24 : Tls.lenWidth (2 ^ 24 - 1) = 3 := by decide
theorem lenWidth_32 : Tls.lenWidth 32 = 1 := by decide
theorem lenWidth_254 : Tls.lenWidth 254 = 1 := by decide

/-- A vector read with `vector` and checked to lie in `lo..hi`: the common
shape of `vector`, `read_nonempty` and `read_bounded`. -/
theorem vector_sound_core (r : Rd) (w : Usize) (hw : Wf r) (h3 : w.val ≤ 3) (lo hi : Nat)
    (hwid : Tls.lenWidth hi = w.val) (s : fictionet_codec.parse.Span) (r' : Rd)
    (hs : s.start.val = r.at.val + w.val) (he : s.end = r'.at)
    (hm : Moved r r' (w.val + beOf 0 ((win r).take w.val)))
    (hk : ¬ (win r).length - w.val < beOf 0 ((win r).take w.val)) (hc : ¬ (win r).length < w.val)
    (hlo : lo ≤ beOf 0 ((win r).take w.val)) (hhi : beOf 0 ((win r).take w.val) ≤ hi) :
    (Tls.opaqueVec ⟨lo, hi⟩).Parses (octs ((win r).take (w.val + beOf 0 ((win r).take w.val))))
      (octs (seg r.bytes.val s.start.val s.end.val)) := by
  rw [seg_vector r r' w.val _ s hw hs he hm (by omega)]
  have hlen : (((win r).drop w.val).take (beOf 0 ((win r).take w.val))).length =
      beOf 0 ((win r).take w.val) := by
    rw [List.length_take, List.length_drop]; omega
  refine ⟨?_, ?_⟩
  · show lo ≤ _ ∧ _ ≤ hi
    rw [octs_length, hlen]; exact ⟨hlo, hhi⟩
  · show Tls.vec _ _ = _
    rw [vec_front _ _ (by omega), Tls.vec, hwid, octs_length, hlen]


/-! ## Lists of items -/

/-- The items of a list as the spec's: the octets at its span are their
encodings back to back, and its count is theirs. -/
def listIs {T α : Type} (g : Tls.Grammar α) (bytes : List U8) (l : tls.wire.List T)
    (xs : List α) : Prop :=
  octs (seg bytes l.span.start.val l.span.end.val) = xs.flatMap g.enc ∧ l.count.val = xs.length

theorem win_nil (r : Rd) (hw : Wf r)
    (h : ¬ (core.num.Usize.saturating_sub r.end r.at != 0#usize) = true) :
    (win r).length = 0 := by
  have hl := left_val r hw
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h
  rw [h] at hl; rw [← hl]; rfl

theorem win_pos (r : Rd) (hw : Wf r)
    (h : (core.num.Usize.saturating_sub r.end r.at != 0#usize) = true) :
    0 < (win r).length := by
  have hl := left_val r hw
  simp only [bne_iff_ne, ne_eq] at h
  have : (core.num.Usize.saturating_sub r.end r.at).val ≠ 0 := by
    intro e; apply h; apply UScalar.eq_of_val_eq; rw [e]; rfl
  omega

theorem at_end (r : Rd) (hw : Wf r) (h : (win r).length = 0) : r.at = r.end := by
  have := win_length r hw
  have := hw.1
  exact UScalar.eq_of_val_eq (by omega)

/-- What `pass_item` gives: the reader moved on, and when it passes an item,
the item took at least one octet and is a valid encoding. -/
def PassPost {α : Type} (g : Tls.Grammar α) (P : α → Prop) (r : Rd)
    (out : core.result.Result Unit tls.Error) (r' : Rd) : Prop :=
  ∃ k, k ≤ (win r).length ∧ Moved r r' k ∧
    (out = .Ok () → 0 < k ∧ ∃ x, g.Parses (octs ((win r).take k)) x ∧ P x)

theorem pass_item_sound {T α : Type} (inst : tls.wire.Wire T) (g : Tls.Grammar α) (P : α → Prop)
    (rel : List U8 → T → α → Prop) (hs : Sound inst.read_from g P rel) (r : Rd) (hw : Wf r) :
    tls.wire.pass_item inst r ⦃ out r' => PassPost g P r out r' ⦄ := by
  unfold tls.wire.pass_item tls.wire.Reader.impl.at
  simp only [bind_ok]
  step with hs r hw as ⟨out, r1, h⟩
  obtain ⟨k, hk, hm, hv⟩ := h
  cases out with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, WP.spec_ok, WP.uncurry'_pair]
    exact ⟨k, hk, hm, fun h => by cases h⟩
  | Ok v =>
    obtain ⟨x, hx, hp, -⟩ := hv v rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    by_cases h0 : r1.at = r.at
    · simp only [h0, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
      exact ⟨k, hk, hm, fun h => by cases h⟩
    · simp only [h0, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
      refine ⟨k, hk, hm, fun _ => ⟨?_, x, hx, hp⟩⟩
      obtain ⟨-, -, ha⟩ := hm
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · exact absurd (UScalar.eq_of_val_eq (by omega)) h0
      · exact hk0

/-- What the loop of `count_items` gives from `r`. -/
def LoopPost {α : Type} (g : Tls.Grammar α) (P : α → Prop) (r : Rd) (count : Usize)
    (failed : Option tls.Error) (b : Slice U8) (a e c : Usize) (f : Option tls.Error) : Prop :=
  b = r.bytes ∧ a = r.end ∧ e = r.end ∧
    (f = none → failed = none ∧ ∃ xs : List α, (∀ x ∈ xs, g.syn x ∧ P x) ∧
      xs.flatMap g.enc = octs (win r) ∧ c.val = count.val + xs.length)

theorem loop_exit {α : Type} (g : Tls.Grammar α) (P : α → Prop) (r : Rd) (count : Usize)
    (failed : Option tls.Error) (hw : Wf r) (h : (win r).length = 0) :
    LoopPost g P r count failed r.bytes r.at r.end count failed := by
  refine ⟨rfl, at_end r hw h, rfl, fun hf => ⟨hf, [], by simp, ?_, by simp⟩⟩
  simp [List.eq_nil_of_length_eq_zero h, octs]

theorem count_loop_sound {T α : Type} (inst : tls.wire.Wire T) (g : Tls.Grammar α)
    (P : α → Prop) (rel : List U8 → T → α → Prop) (hs : Sound inst.read_from g P rel) :
    ∀ (n : Nat) (r : Rd) (count : Usize) (failed : Option tls.Error), (win r).length ≤ n →
      Wf r → count.val + (win r).length ≤ Usize.max →
      tls.wire.count_items_loop inst r count failed ⦃ b a e c f =>
        LoopPost g P r count failed b a e c f ⦄ := by
  intro n
  induction n with
  | zero =>
    intro r count failed hn hw hmax
    rw [tls.wire.count_items_loop]
    unfold tls.wire.Reader.left
    simp only [bind_ok]
    have h0 : ¬ (core.num.Usize.saturating_sub r.end r.at != 0#usize) = true := by
      intro h; have := win_pos r hw h; omega
    simp only [h0, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
    exact loop_exit g P r count failed hw (by omega)
  | succ n ih =>
    intro r count failed hn hw hmax
    rw [tls.wire.count_items_loop]
    unfold tls.wire.Reader.left
    simp only [bind_ok]
    by_cases h0 : (core.num.Usize.saturating_sub r.end r.at != 0#usize) = true
    · simp only [h0, ↓reduceIte]
      have hpos := win_pos r hw h0
      step with pass_item_sound inst g P rel hs r hw as ⟨out, r1, h⟩
      obtain ⟨k, hk, hm, hv⟩ := h
      have hw1 : Wf r1 := wf_moved hw hm hk
      have hl1 : (win r1).length = (win r).length - k := length_moved hw hm hk
      cases out with
      | Ok u =>
        obtain ⟨hk0, x, hx, hp⟩ := hv rfl
        simp only
        step as ⟨c1, hc1⟩
        refine WP.spec_mono (ih r1 c1 failed (by omega) hw1 (by omega)) ?_
        rintro ⟨b, a, e, c, f⟩ h
        simp only [WP.uncurry'_pair] at h ⊢
        obtain ⟨hb, ha, he, hf⟩ := h
        obtain ⟨hb1, he1, ha1⟩ := hm
        refine ⟨by rw [hb, hb1], by rw [ha, he1], by rw [he, he1], fun hn => ?_⟩
        obtain ⟨hfail, xs, hxs, hflat, hc⟩ := hf hn
        refine ⟨hfail, x :: xs, ?_, ?_, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨hx.1, hp⟩
          · exact hxs y hy
        · rw [List.flatMap_cons, hx.2, hflat, win_moved ⟨hb1, he1, ha1⟩, ← octs_append,
            List.take_append_drop]
        · rw [hc, hc1, List.length_cons]; omega
      | Err err =>
        simp only
        step with rest_spec r1 hw1 as ⟨sp, r2, hsp, hm2⟩
        have hw2 : Wf r2 := wf_moved hw1 hm2 (le_refl _)
        have hl2 : (win r2).length = 0 := by rw [length_moved hw1 hm2 (le_refl _)]; omega
        refine WP.spec_mono (ih r2 count (some err) (by omega) hw2 (by omega)) ?_
        rintro ⟨b, a, e, c, f⟩ h
        simp only [WP.uncurry'_pair] at h ⊢
        obtain ⟨hb, ha, he, hf⟩ := h
        obtain ⟨hb1, he1, -⟩ := hm
        obtain ⟨hb2, he2, -⟩ := hm2
        refine ⟨by rw [hb, hb2, hb1], by rw [ha, he2, he1], by rw [he, he2, he1], fun hn => ?_⟩
        exact absurd (hf hn).1 (by simp)
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
      exact loop_exit g P r count failed hw (win_nil r hw h0)

/-- `pass_item` passed an item of `n` octets. -/
def PassDone (r : Rd) (n : Nat) (out : core.result.Result Unit tls.Error) (r' : Rd) : Prop :=
  out = .Ok () ∧ Moved r r' n

theorem pass_item_complete {T α : Type} (inst : tls.wire.Wire T) (g : Tls.Grammar α)
    (Q : α → Prop) (rel : List U8 → T → α → Prop) (hc : Complete inst.read_from g Q rel)
    (r : Rd) (hw : Wf r) (pre tail : List U8) (x : α) (hwin : win r = pre ++ tail)
    (hx : g.Parses (octs pre) x) (hq : Q x) (hne : pre ≠ []) :
    tls.wire.pass_item inst r ⦃ out r' => PassDone r pre.length out r' ⦄ := by
  unfold tls.wire.pass_item tls.wire.Reader.impl.at
  simp only [bind_ok]
  step with hc r hw pre tail x hwin hx hq as ⟨out, r1, h⟩
  obtain ⟨v, rfl, hm, -⟩ := h
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have h0 : ¬ r1.at = r.at := by
    intro e
    obtain ⟨-, -, ha⟩ := hm
    rw [e] at ha
    have : pre.length ≠ 0 := by simpa using hne
    omega
  simp only [h0, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
  exact ⟨rfl, hm⟩

/-- What the loop of `count_items` gives on valid items. -/
def LoopDone (count : Usize) (n : Nat) (c : Usize) (f : Option tls.Error) : Prop :=
  f = none ∧ c.val = count.val + n

theorem count_loop_complete {T α : Type} (inst : tls.wire.Wire T) (g : Tls.Grammar α)
    (Q : α → Prop) (rel : List U8 → T → α → Prop) (hc : Complete inst.read_from g Q rel) :
    ∀ (xs : List α) (r : Rd) (count : Usize), Wf r → (∀ x ∈ xs, g.syn x ∧ Q x ∧ g.enc x ≠ []) →
      octs (win r) = xs.flatMap g.enc → count.val + (win r).length ≤ Usize.max →
      tls.wire.count_items_loop inst r count none ⦃ b a e c f =>
        LoopDone count xs.length c f ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro r count hw _ hflat hmax
    have hnil : (win r).length = 0 := by
      have := congrArg List.length hflat; simpa using this
    rw [tls.wire.count_items_loop]
    unfold tls.wire.Reader.left
    simp only [bind_ok]
    have h0 : ¬ (core.num.Usize.saturating_sub r.end r.at != 0#usize) = true := by
      intro h; have := win_pos r hw h; omega
    simp only [h0, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
    exact ⟨rfl, by simp⟩
  | cons x xs ih =>
    intro r count hw hxs hflat hmax
    obtain ⟨hsyn, hq, hne⟩ := hxs x (List.mem_cons_self ..)
    rw [List.flatMap_cons] at hflat
    have hlen : (g.enc x).length ≤ (win r).length := by
      have := congrArg List.length hflat; simp only [octs_length, List.length_append] at this
      omega
    have hsplit : octs (win r) = octs ((win r).take (g.enc x).length) ++
        octs ((win r).drop (g.enc x).length) := by rw [← octs_append, List.take_append_drop]
    have hlt : (octs ((win r).take (g.enc x).length)).length = (g.enc x).length := by
      rw [octs_length, List.length_take]; omega
    have hpre : octs ((win r).take (g.enc x).length) = g.enc x := by
      rw [hsplit] at hflat; exact (List.append_inj hflat hlt).1
    have htail : octs ((win r).drop (g.enc x).length) = xs.flatMap g.enc := by
      rw [hsplit] at hflat; exact (List.append_inj hflat hlt).2
    have hne' : (g.enc x).length ≠ 0 := by simpa using hne
    have hl := left_val r hw
    rw [tls.wire.count_items_loop]
    unfold tls.wire.Reader.left
    simp only [bind_ok]
    have h0 : (core.num.Usize.saturating_sub r.end r.at != 0#usize) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro e; have := congrArg UScalar.val e; rw [hl] at this
      have h00 : (0#usize).val = 0 := rfl
      omega
    simp only [h0, ↓reduceIte]
    have hpl : ((win r).take (g.enc x).length).length = (g.enc x).length := by
      rw [List.length_take]; omega
    have hpne : (win r).take (g.enc x).length ≠ [] := by
      intro e; rw [e] at hpl; exact hne' hpl.symm
    step with pass_item_complete inst g Q rel hc r hw _ _ x
      (List.take_append_drop _ _).symm ⟨hsyn, hpre.symm⟩ hq hpne as ⟨out, r1, h⟩
    obtain ⟨rfl, hm⟩ := h
    simp only
    rw [hpl] at hm
    have hw1 : Wf r1 := wf_moved hw hm hlen
    have hl1 : (win r1).length = (win r).length - (g.enc x).length := length_moved hw hm hlen
    step as ⟨c1, hc1⟩
    refine WP.spec_mono (ih r1 c1 hw1 (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      (by rw [win_moved hm]; exact htail) (by omega)) ?_
    rintro ⟨b, a, e, c, f⟩ h
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨hf, hc⟩ := h
    refine ⟨hf, ?_⟩
    rw [hc, hc1, List.length_cons]; omega

theorem win_max (r : Rd) (hw : Wf r) : (win r).length ≤ Usize.max := by
  have := win_length r hw
  have := r.bytes.property
  have := hw.2
  omega

/-- What `count_items` gives: the items to the end of the reader. -/
def CountPost {α : Type} (g : Tls.Grammar α) (P : α → Prop) (r : Rd)
    (out : core.result.Result Usize tls.Error) : Prop :=
  ∀ c, out = .Ok c → ∃ xs : List α, (∀ x ∈ xs, g.syn x ∧ P x) ∧ xs.flatMap g.enc = octs (win r) ∧
    c.val = xs.length

theorem count_items_sound {T α : Type} (inst : tls.wire.Wire T) (g : Tls.Grammar α)
    (P : α → Prop) (rel : List U8 → T → α → Prop) (hs : Sound inst.read_from g P rel)
    (r : Rd) (hw : Wf r) :
    tls.wire.count_items inst r ⦃ out r' => CountPost g P r out ⦄ := by
  unfold tls.wire.count_items
  step with count_loop_sound inst g P rel hs _ r 0#usize none (le_refl _) hw
    (by have := win_max r hw; simp; omega) as ⟨b, a, e, c, f, h⟩
  obtain ⟨-, -, -, hf⟩ := h
  cases f with
  | none =>
    simp only [WP.spec_ok, WP.uncurry'_pair]
    intro c' hc'
    cases hc'
    obtain ⟨-, xs, hxs, hflat, hc⟩ := hf rfl
    exact ⟨xs, hxs, hflat, by simp at hc; exact hc⟩
  | some err =>
    simp only [WP.spec_ok, WP.uncurry'_pair]
    intro c' hc'; cases hc'

/-- `count_items` read `n` items. -/
def CountDone (n : Nat) (out : core.result.Result Usize tls.Error) : Prop :=
  ∃ c, out = .Ok c ∧ c.val = n

theorem count_items_complete {T α : Type} (inst : tls.wire.Wire T) (g : Tls.Grammar α)
    (Q : α → Prop) (rel : List U8 → T → α → Prop) (hc : Complete inst.read_from g Q rel)
    (r : Rd) (hw : Wf r) (xs : List α) (hxs : ∀ x ∈ xs, g.syn x ∧ Q x ∧ g.enc x ≠ [])
    (hflat : octs (win r) = xs.flatMap g.enc) :
    tls.wire.count_items inst r ⦃ out r' => CountDone xs.length out ⦄ := by
  unfold tls.wire.count_items
  step with count_loop_complete inst g Q rel hc xs r 0#usize hw hxs hflat
    (by have := win_max r hw; simp; omega) as ⟨b, a, e, c, f, h⟩
  obtain ⟨rfl, hc⟩ := h
  simp only [WP.spec_ok, WP.uncurry'_pair]
  exact ⟨c, rfl, by simp at hc; exact hc⟩

/-- The reader `over` gives for a span inside the bytes. -/
theorem over_eq (bytes : Slice U8) (s : fictionet_codec.parse.Span) (h1 : s.start.val ≤ s.end.val)
    (h2 : s.end.val ≤ bytes.val.length) :
    tls.wire.Reader.over bytes s = ok (.Ok { bytes, «at» := s.start, «end» := s.end }) := by
  unfold tls.wire.Reader.over
  have c1 : ¬ s.start > s.end := by scalar_tac
  have hlen := Slice.len_val bytes
  have c2 : ¬ s.end > Slice.len bytes := by
    intro h
    have : (Slice.len bytes).val < s.end.val := h
    simp only [Slice.length] at hlen
    omega
  simp only [c1, c2, ↓reduceIte]

/-- What `list_of` gives: the items in the next `n` octets. -/
def ListPost {T α : Type} (g : Tls.Grammar α) (P : α → Prop) (r : Rd) (n : Nat)
    (out : core.result.Result (tls.wire.List T) tls.Error) (r' : Rd) : Prop :=
  ∃ k, k ≤ (win r).length ∧ Moved r r' k ∧
    ∀ l, out = .Ok l → k = n ∧ ∃ xs : List α, (∀ x ∈ xs, g.syn x ∧ P x) ∧
      listIs g r.bytes.val l xs ∧ xs.flatMap g.enc = octs ((win r).take k)

theorem list_of_sound {T α : Type} (inst : tls.wire.Wire T) (g : Tls.Grammar α)
    (P : α → Prop) (rel : List U8 → T → α → Prop) (hs : Sound inst.read_from g P rel)
    (r : Rd) (n : Usize) (hw : Wf r) :
    tls.wire.Reader.list_of inst r n ⦃ out r' => ListPost g P r n.val out r' ⦄ := by
  unfold tls.wire.Reader.list_of
  step with span_spec r n hw as ⟨out, r1, h1⟩
  by_cases hc : (win r).length < n.val
  · simp only [hc, ↓reduceIte] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, WP.spec_ok,
      WP.uncurry'_pair]
    exact ⟨0, by omega, moved_refl _, fun l h => by cases h⟩
  · simp only [hc, ↓reduceIte] at h1
    obtain ⟨rfl, hm⟩ := h1
    have hw1 := hw.1; have hw2 := hw.2
    have hl := win_length r hw
    obtain ⟨hb, he, ha⟩ := hm
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [over_eq _ _ (by simp only; omega) (by simp only; rw [hb]; omega)]
    simp only [bind_ok]
    have hwo : Wf { bytes := r1.bytes, «at» := r.at, «end» := r1.at } := by
      refine ⟨?_, ?_⟩
      · show r.at.val ≤ r1.at.val; omega
      · show r1.at.val ≤ r1.bytes.val.length; rw [hb]; omega
    have hwin : win { bytes := r1.bytes, «at» := r.at, «end» := r1.at } = (win r).take n.val := by
      rw [take_win r n.val (by omega)]; simp only [win, hb, ha]
    step with count_items_sound inst g P rel hs _ hwo as ⟨out2, r2, h2⟩
    cases out2 with
    | Ok c =>
      obtain ⟨xs, hxs, hflat, hcount⟩ := h2 c rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, tls.wire.List.new,
        WP.spec_ok, WP.uncurry'_pair]
      refine ⟨n.val, by omega, ⟨hb, he, ha⟩, fun l hl' => ?_⟩
      cases hl'
      refine ⟨rfl, xs, hxs, ⟨?_, hcount⟩, ?_⟩
      · show octs (seg r.bytes.val r.at.val r1.at.val) = _
        rw [hflat]; simp only [win, hb]
      · rw [hflat, hwin]
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, WP.spec_ok,
        WP.uncurry'_pair]
      exact ⟨n.val, by omega, ⟨hb, he, ha⟩, fun l h => by cases h⟩

/-- What `list_of` gives on valid items. -/
def ListDone {T α : Type} (g : Tls.Grammar α) (r : Rd) (n : Nat) (xs : List α)
    (out : core.result.Result (tls.wire.List T) tls.Error) (r' : Rd) : Prop :=
  ∃ l, out = .Ok l ∧ Moved r r' n ∧ listIs g r.bytes.val l xs

theorem list_of_complete {T α : Type} (inst : tls.wire.Wire T) (g : Tls.Grammar α)
    (Q : α → Prop) (rel : List U8 → T → α → Prop) (hc : Complete inst.read_from g Q rel)
    (r : Rd) (n : Usize) (hw : Wf r) (xs : List α) (hxs : ∀ x ∈ xs, g.syn x ∧ Q x ∧ g.enc x ≠ [])
    (hn : n.val ≤ (win r).length) (hflat : octs ((win r).take n.val) = xs.flatMap g.enc) :
    tls.wire.Reader.list_of inst r n ⦃ out r' => ListDone g r n.val xs out r' ⦄ := by
  unfold tls.wire.Reader.list_of
  step with span_spec r n hw as ⟨out, r1, h1⟩
  have hc' : ¬ (win r).length < n.val := by omega
  simp only [hc', ↓reduceIte] at h1
  obtain ⟨rfl, hm⟩ := h1
  have hw1 := hw.1; have hw2 := hw.2
  have hl := win_length r hw
  obtain ⟨hb, he, ha⟩ := hm
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [over_eq _ _ (by simp only; omega) (by simp only; rw [hb]; omega)]
  simp only [bind_ok]
  have hwo : Wf { bytes := r1.bytes, «at» := r.at, «end» := r1.at } := by
    refine ⟨?_, ?_⟩
    · show r.at.val ≤ r1.at.val; omega
    · show r1.at.val ≤ r1.bytes.val.length; rw [hb]; omega
  have hwin : win { bytes := r1.bytes, «at» := r.at, «end» := r1.at } = (win r).take n.val := by
    rw [take_win r n.val (by omega)]; simp only [win, hb, ha]
  step with count_items_complete inst g Q rel hc _ hwo xs hxs (by rw [hwin]; exact hflat)
    as ⟨out2, r2, h2⟩
  obtain ⟨c, rfl, hcount⟩ := h2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, tls.wire.List.new,
    WP.spec_ok, WP.uncurry'_pair]
  refine ⟨_, rfl, ⟨hb, he, ha⟩, ?_, hcount⟩
  show octs (seg r.bytes.val r.at.val r1.at.val) = _
  rw [← hflat, ← hwin]; simp only [win, hb]


/-! ## Readers of one grammar's values -/

/-- Propagating an error through `?`. -/
macro "err_simp" : tactic => `(tactic| simp only [core.result.Result.Insts.CoreOpsTry.branch,
  bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
  core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, WP.spec_ok, WP.uncurry'_pair])

theorem take_len (r : Rd) (w : Nat) (h : w ≤ (win r).length) : ((win r).take w).length = w := by
  rw [List.length_take]; omega

/-- A valid `opaqueVec` encoding: its length field, then the body. -/
theorem opaque_parts (lo hi w : Nat) (hwid : Tls.lenWidth hi = w) (pre : List U8) (x : Tls.Bytes)
    (hx : (Tls.opaqueVec ⟨lo, hi⟩).Parses (octs pre) x) :
    octs pre = Tls.be w x.length ++ x ∧ lo ≤ x.length ∧ x.length ≤ hi := by
  obtain ⟨⟨h1, h2⟩, he⟩ := hx
  refine ⟨?_, h1, h2⟩
  rw [← he]; simp only [Tls.opaqueVec, Tls.vec, hwid]

theorem vector_sound (w : Usize) (h3 : w.val ≤ 3) (hi : Nat) (hwid : Tls.lenWidth hi = w.val)
    (hhi : hi + 1 = 256 ^ w.val) :
    Sound (fun r => tls.wire.Reader.vector r w) (Tls.opaqueVec ⟨0, hi⟩) (fun _ => True) spanIs := by
  intro r hw
  refine WP.spec_mono (vector_spec r w hw h3) ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  split_ifs at h with hc1 hc2
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, by omega, moved_refl _, fun v hv => by cases hv⟩
  · obtain ⟨rfl, hm⟩ := h
    exact ⟨w.val, by omega, hm, fun v hv => by cases hv⟩
  · obtain ⟨s, rfl, hs, he, hm⟩ := h
    have hlt := beOf_lt ((win r).take w.val)
    rw [take_len r w.val (by omega)] at hlt
    refine ⟨_, by omega, hm, fun v hv => ?_⟩
    cases hv
    exact ⟨_, vector_sound_core r w hw h3 0 hi hwid s r' hs he hm hc2 hc1 (by omega) (by omega),
      trivial, rfl⟩

theorem vector_complete (w : Usize) (h3 : w.val ≤ 3) (hi : Nat) (hwid : Tls.lenWidth hi = w.val)
    (hhi : hi < 256 ^ w.val) (lo : Nat) :
    Complete (fun r => tls.wire.Reader.vector r w) (Tls.opaqueVec ⟨lo, hi⟩) (fun _ => True)
      spanIs := by
  intro r hw pre tail x hwin hx _
  obtain ⟨hpre, -, hle⟩ := opaque_parts lo hi w.val hwid pre x hx
  obtain ⟨hn, hlen, hbody⟩ := vec_back (win r) pre tail w.val x hwin hpre (by omega)
  have hL : pre.length ≤ (win r).length := by rw [hwin, List.length_append]; omega
  refine WP.spec_mono (vector_spec r w hw h3) ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  rw [hn] at h
  have c1 : ¬ (win r).length < w.val := by omega
  have c2 : ¬ (win r).length - w.val < x.length := by omega
  simp only [c1, c2, ↓reduceIte] at h
  obtain ⟨s, rfl, hs, he, hm⟩ := h
  refine ⟨s, rfl, by rw [← hlen]; exact hm, ?_⟩
  show octs (seg r.bytes.val s.start.val s.end.val) = x
  rw [seg_vector r r' w.val x.length s hw hs he hm (by omega), hbody]

theorem nonempty_eq (s : fictionet_codec.parse.Span) :
    tls.nonempty s = ok (if s.end.val ≤ s.start.val then .Err .Length else .Ok ()) := by
  unfold tls.nonempty fictionet_codec.parse.Span.is_empty
  simp only [bind_ok]
  by_cases h : s.end.val ≤ s.start.val
  · have h' : s.end ≤ s.start := h
    simp [h', h]
  · have h' : ¬ s.end ≤ s.start := h
    simp [h', h]

theorem read_nonempty_sound (w : Usize) (h3 : w.val ≤ 3) (hi : Nat)
    (hwid : Tls.lenWidth hi = w.val) (hhi : hi + 1 = 256 ^ w.val) :
    Sound (fun r => tls.read_nonempty r w) (Tls.opaqueVec ⟨1, hi⟩) (fun _ => True) spanIs := by
  intro r hw
  unfold tls.read_nonempty
  step with vector_spec r w hw h3 as ⟨out, r1, h⟩
  split_ifs at h with hc1 hc2
  · obtain ⟨rfl, rfl⟩ := h
    err_simp
    exact ⟨0, by omega, moved_refl _, fun v hv => by cases hv⟩
  · obtain ⟨rfl, hm⟩ := h
    err_simp
    exact ⟨w.val, by omega, hm, fun v hv => by cases hv⟩
  · obtain ⟨s, rfl, hs, he, hm⟩ := h
    have hlt := beOf_lt ((win r).take w.val)
    rw [take_len r w.val (by omega)] at hlt
    have hse : s.end.val = s.start.val + beOf 0 ((win r).take w.val) := by
      rw [he, hm.2.2, hs]; omega
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, nonempty_eq]
    by_cases h0 : s.end.val ≤ s.start.val
    · simp only [h0, ↓reduceIte]
      err_simp
      exact ⟨_, by omega, hm, fun v hv => by cases hv⟩
    · simp only [h0, ↓reduceIte]
      err_simp
      refine ⟨_, by omega, hm, fun v hv => ?_⟩
      cases hv
      exact ⟨_, vector_sound_core r w hw h3 1 hi hwid s r1 hs he hm hc2 hc1 (by omega)
        (by omega), trivial, rfl⟩

theorem read_nonempty_complete (w : Usize) (h3 : w.val ≤ 3) (hi : Nat)
    (hwid : Tls.lenWidth hi = w.val) (hhi : hi < 256 ^ w.val) :
    Complete (fun r => tls.read_nonempty r w) (Tls.opaqueVec ⟨1, hi⟩) (fun _ => True) spanIs := by
  intro r hw pre tail x hwin hx _
  obtain ⟨-, hlo, -⟩ := opaque_parts 1 hi w.val hwid pre x hx
  unfold tls.read_nonempty
  step with vector_complete w h3 hi hwid hhi 1 r hw pre tail x hwin hx trivial as ⟨out, r1, h⟩
  obtain ⟨s, rfl, hm, hs⟩ := h
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, nonempty_eq]
  have h0 : ¬ s.end.val ≤ s.start.val := by
    intro h
    have : seg r.bytes.val s.start.val s.end.val = [] := by simp [seg]; omega
    have hx0 := hs
    simp only [spanIs, this] at hx0
    rw [← hx0] at hlo; simp [octs] at hlo
  simp only [h0, ↓reduceIte]
  err_simp
  exact ⟨s, rfl, hm, hs⟩

theorem within_eq (n lo hi : Usize) :
    tls.within n lo hi = ok (if n.val < lo.val ∨ hi.val < n.val then .Err .Length else .Ok ()) := by
  unfold tls.within
  by_cases h1 : n.val < lo.val
  · have : n < lo := h1
    simp [this, h1]
  · have : ¬ n < lo := h1
    by_cases h2 : hi.val < n.val
    · have : n > hi := h2
      simp [*]
    · have : ¬ n > hi := h2
      simp [*]

theorem pairs_eq (n lo hi : Usize) :
    tls.pairs n lo hi = ok (if n.val < lo.val ∨ hi.val < n.val ∨ n.val % 2 ≠ 0 then .Err .Length
      else .Ok ()) := by
  unfold tls.pairs
  by_cases h1 : n.val < lo.val
  · have : n < lo := h1
    simp [this, h1]
  · have : ¬ n < lo := h1
    by_cases h2 : hi.val < n.val
    · have : n > hi := h2
      simp [*]
    · have : ¬ n > hi := h2
      simp only [this, h1, h2, ↓reduceIte, bind_ok, core.num.Usize.is_multiple_of,
        UScalar.is_multiple_of, false_or]
      by_cases h3 : n.val % 2 = 0
      · simp [h3]; omega
      · simp [h3]

/-- `read_bounded`: a length of `w` octets at most `max`, then that many octets. -/
theorem read_bounded_sound (w : Usize) (h3 : w.val ≤ 3) (mx : Usize) (m : Nat) (hmv : mx.val = m)
    (hwid : Tls.lenWidth m = w.val) :
    Sound (fun r => tls.read_bounded r w mx) (Tls.opaqueVec ⟨0, m⟩) (fun _ => True) spanIs := by
  subst hmv
  intro r hw
  have hl := win_length r hw
  unfold tls.read_bounded
  step with number_spec r w hw (by omega) as ⟨out, r1, h⟩
  split_ifs at h with hc1
  · obtain ⟨rfl, rfl⟩ := h
    err_simp
    exact ⟨0, by omega, moved_refl _, fun v hv => by cases hv⟩
  · obtain ⟨⟨v, rfl, hv⟩, hm, hlt⟩ := h
    have h24 := pow_le_24 w.val h3
    have hn : (UScalar.cast .Usize v).val = v.val := cast_usize_val v (by omega)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, within_eq]
    by_cases hw0 : (UScalar.cast .Usize v).val < (0#usize).val ∨ mx.val < (UScalar.cast .Usize v).val
    · simp only [hw0, ↓reduceIte]
      err_simp
      exact ⟨w.val, by omega, hm, fun v hv => by cases hv⟩
    · simp only [hw0, ↓reduceIte, bind_ok]
      have hwf1 : Wf r1 := wf_moved hw hm (by omega)
      have hl1 : (win r1).length = (win r).length - w.val := length_moved hw hm (by omega)
      step with span_spec r1 (UScalar.cast .Usize v) hwf1 as ⟨out2, r2, h2⟩
      split_ifs at h2 with hc2
      · obtain ⟨rfl, rfl⟩ := h2
        exact ⟨w.val, by omega, hm, fun v hv => by cases hv⟩
      · obtain ⟨rfl, hm2⟩ := h2
        have hmm := moved_trans hm hm2
        rw [hn, hv] at hmm
        refine ⟨_, by omega, hmm, fun s hs => ?_⟩
        cases hs
        rw [hn, hv] at hc2 hw0
        exact ⟨_, vector_sound_core r w hw h3 0 mx.val hwid _ r2 hm.2.2 rfl hmm (by omega) hc1
          (by omega) (by omega), trivial, rfl⟩

theorem read_bounded_complete (w : Usize) (h3 : w.val ≤ 3) (mx : Usize) (m : Nat) (hmv : mx.val = m)
    (hwid : Tls.lenWidth m = w.val) (hmx : m < 256 ^ w.val) :
    Complete (fun r => tls.read_bounded r w mx) (Tls.opaqueVec ⟨0, m⟩) (fun _ => True)
      spanIs := by
  subst hmv
  intro r hw pre tail x hwin hx _
  have hl := win_length r hw
  obtain ⟨hpre, -, hle⟩ := opaque_parts 0 mx.val w.val hwid pre x hx
  obtain ⟨hn, hlen, hbody⟩ := vec_back (win r) pre tail w.val x hwin hpre (by omega)
  have hL : pre.length ≤ (win r).length := by rw [hwin, List.length_append]; omega
  unfold tls.read_bounded
  step with number_spec r w hw (by omega) as ⟨out, r1, h⟩
  have hc1 : ¬ (win r).length < w.val := by omega
  simp only [hc1, ↓reduceIte] at h
  obtain ⟨⟨v, rfl, hv⟩, hm, hlt⟩ := h
  have h24 := pow_le_24 w.val h3
  rw [hn] at hv
  have hcn : (UScalar.cast .Usize v).val = x.length := by rw [cast_usize_val v (by omega), hv]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, within_eq]
  have hw0 : ¬ ((UScalar.cast .Usize v).val < (0#usize).val ∨ mx.val < (UScalar.cast .Usize v).val) := by
    rw [hcn]; simp; omega
  simp only [hw0, ↓reduceIte, bind_ok]
  have hwf1 : Wf r1 := wf_moved hw hm (by omega)
  have hl1 : (win r1).length = (win r).length - w.val := length_moved hw hm (by omega)
  step with span_spec r1 (UScalar.cast .Usize v) hwf1 as ⟨out2, r2, h2⟩
  have hc2 : ¬ (win r1).length < (UScalar.cast .Usize v).val := by omega
  simp only [hc2, ↓reduceIte] at h2
  obtain ⟨rfl, hm2⟩ := h2
  have hmm := moved_trans hm hm2
  rw [hcn] at hmm
  refine ⟨_, rfl, by rw [← hlen]; exact hmm, ?_⟩
  show octs (seg r.bytes.val r1.at.val r2.at.val) = x
  have hsv := seg_vector r r2 w.val x.length ⟨r1.at, r2.at⟩ hw hm.2.2 rfl hmm (by omega)
  simp only at hsv
  rw [hsv, hbody]

/-- The spec's `uint16` of a translated one. -/
def u16Is (_ : List U8) (v : U16) (x : UInt16) : Prop := x.toNat = v.val
/-- The spec's `uint32` of a translated one. -/
def u32Is (_ : List U8) (v : U32) (x : UInt32) : Prop := x.toNat = v.val
/-- The spec's `uint8` of a translated one. -/
def u8Is (_ : List U8) (v : U8) (x : UInt8) : Prop := x.toNat = v.val

/-- One `uint8`. -/
def u8G : Tls.Grammar UInt8 := Tls.certificateTypeG

theorem u16_spec (r : Rd) (hw : Wf r) :
    tls.wire.Reader.u16 r ⦃ out r' =>
      if (win r).length < 2 then out = .Err .Cut ∧ r' = r
      else (∃ v, out = .Ok v ∧ v.val = beOf 0 ((win r).take 2)) ∧ Moved r r' 2 ⦄ := by
  unfold tls.wire.Reader.u16
  step with number_spec r 2#usize hw (by simp) as ⟨out, r1, h⟩
  split_ifs at h with hc
  · obtain ⟨rfl, rfl⟩ := h
    err_simp
    simp [hc]
  · obtain ⟨⟨v, rfl, hv⟩, hm, hlt⟩ := h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, WP.spec_ok,
      WP.uncurry'_pair, hc, ↓reduceIte]
    exact ⟨⟨_, rfl, by rw [cast_u16_val v (by rw [hv]; simpa using hlt), hv]⟩, hm⟩

theorem u32_spec (r : Rd) (hw : Wf r) :
    tls.wire.Reader.u32 r ⦃ out r' =>
      if (win r).length < 4 then out = .Err .Cut ∧ r' = r
      else (∃ v, out = .Ok v ∧ v.val = beOf 0 ((win r).take 4)) ∧ Moved r r' 4 ⦄ := by
  unfold tls.wire.Reader.u32
  step with number_spec r 4#usize hw (by simp) as ⟨out, r1, h⟩
  split_ifs at h with hc
  · obtain ⟨rfl, rfl⟩ := h
    err_simp
    simp [hc]
  · obtain ⟨⟨v, rfl, hv⟩, hm, hlt⟩ := h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, WP.spec_ok,
      WP.uncurry'_pair, hc, ↓reduceIte]
    exact ⟨⟨_, rfl, by rw [cast_u32_val v (by rw [hv]; simpa using hlt), hv]⟩, hm⟩

theorem u16_sound : Sound tls.wire.Reader.u16 Tls.u16G (fun _ => True) u16Is := by
  intro r hw
  refine WP.spec_mono (u16_spec r hw) ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  split_ifs at h with hc
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, by omega, moved_refl _, fun v hv => by cases hv⟩
  · obtain ⟨⟨v, rfl, hv⟩, hm⟩ := h
    refine ⟨2, by omega, hm, fun v' hv' => ?_⟩
    cases hv'
    have hlt := beOf_lt ((win r).take 2)
    rw [take_len r 2 (by omega)] at hlt
    refine ⟨UInt16.ofNat v.val, ⟨trivial, ?_⟩, trivial, ?_⟩
    · show Tls.be 2 (UInt16.ofNat v.val).toNat = _
      have := be_beOf ((win r).take 2)
      rw [take_len r 2 (by omega)] at this
      rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by rw [hv]; simpa using hlt), hv, this]
    · show (UInt16.ofNat v.val).toNat = v.val
      rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by rw [hv]; simpa using hlt)]

theorem u16_complete : Complete tls.wire.Reader.u16 Tls.u16G (fun _ => True) u16Is := by
  intro r hw pre tail x hwin hx _
  obtain ⟨-, he⟩ := hx
  have hpre : octs pre = Tls.be 2 x.toNat := he.symm
  have hlen : pre.length = 2 := by
    have := congrArg List.length hpre; simpa [be_length] using this
  have hL : 2 ≤ (win r).length := by rw [hwin, List.length_append]; omega
  have htake : (win r).take 2 = pre := by rw [hwin, List.take_left' hlen]
  have hb : beOf 0 ((win r).take 2) = x.toNat := by
    rw [htake]; apply beOf_of_be pre x.toNat (by rw [hlen]; exact hpre)
    rw [hlen]; have := x.toNat_lt; simpa using this
  refine WP.spec_mono (u16_spec r hw) ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  have hc : ¬ (win r).length < 2 := by omega
  simp only [hc, ↓reduceIte] at h
  obtain ⟨⟨v, rfl, hv⟩, hm⟩ := h
  exact ⟨v, rfl, by rw [hlen]; exact hm, by show x.toNat = v.val; rw [hv, hb]⟩

theorem u32_sound : Sound tls.wire.Reader.u32 Tls.u32G (fun _ => True) u32Is := by
  intro r hw
  refine WP.spec_mono (u32_spec r hw) ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  split_ifs at h with hc
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, by omega, moved_refl _, fun v hv => by cases hv⟩
  · obtain ⟨⟨v, rfl, hv⟩, hm⟩ := h
    refine ⟨4, by omega, hm, fun v' hv' => ?_⟩
    cases hv'
    have hlt := beOf_lt ((win r).take 4)
    rw [take_len r 4 (by omega)] at hlt
    refine ⟨UInt32.ofNat v.val, ⟨trivial, ?_⟩, trivial, ?_⟩
    · show Tls.be 4 (UInt32.ofNat v.val).toNat = _
      have := be_beOf ((win r).take 4)
      rw [take_len r 4 (by omega)] at this
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by rw [hv]; simpa using hlt), hv, this]
    · show (UInt32.ofNat v.val).toNat = v.val
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by rw [hv]; simpa using hlt)]

theorem u32_complete : Complete tls.wire.Reader.u32 Tls.u32G (fun _ => True) u32Is := by
  intro r hw pre tail x hwin hx _
  obtain ⟨-, he⟩ := hx
  have hpre : octs pre = Tls.be 4 x.toNat := he.symm
  have hlen : pre.length = 4 := by
    have := congrArg List.length hpre; simpa [be_length] using this
  have hL : 4 ≤ (win r).length := by rw [hwin, List.length_append]; omega
  have htake : (win r).take 4 = pre := by rw [hwin, List.take_left' hlen]
  have hb : beOf 0 ((win r).take 4) = x.toNat := by
    rw [htake]; apply beOf_of_be pre x.toNat (by rw [hlen]; exact hpre)
    rw [hlen]; have := x.toNat_lt; simpa using this
  refine WP.spec_mono (u32_spec r hw) ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  have hc : ¬ (win r).length < 4 := by omega
  simp only [hc, ↓reduceIte] at h
  obtain ⟨⟨v, rfl, hv⟩, hm⟩ := h
  exact ⟨v, rfl, by rw [hlen]; exact hm, by show x.toNat = v.val; rw [hv, hb]⟩

theorem byte_sound : Sound tls.wire.Reader.byte u8G (fun _ => True) u8Is := by
  intro r hw
  refine WP.spec_mono (byte_spec r hw) ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  split_ifs at h with hc
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, by omega, moved_refl _, fun v hv => by cases hv⟩
  · obtain ⟨rfl, hm⟩ := h
    refine ⟨1, by omega, hm, fun v' hv' => ?_⟩
    cases hv'
    refine ⟨oct (win r)[0]!, ⟨trivial, ?_⟩, trivial, rfl⟩
    show [oct (win r)[0]!] = octs ((win r).take 1)
    obtain ⟨b, l, hbl⟩ : ∃ b l, win r = b :: l := by
      cases h : win r with
      | nil => rw [h] at hc; simp at hc
      | cons b l => exact ⟨b, l, rfl⟩
    rw [hbl]; rfl

theorem byte_complete : Complete tls.wire.Reader.byte u8G (fun _ => True) u8Is := by
  intro r hw pre tail x hwin hx _
  obtain ⟨-, he⟩ := hx
  have hpre : octs pre = [x] := he.symm
  obtain ⟨b, hb⟩ : ∃ b, pre = [b] := by
    cases pre with
    | nil => simp [octs] at hpre
    | cons b l =>
      cases l with
      | nil => exact ⟨b, rfl⟩
      | cons c l => simp [octs] at hpre
  subst hb
  have hbx : oct b = x := by simpa [octs] using hpre
  refine WP.spec_mono (byte_spec r hw) ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  have hc : ¬ (win r).length < 1 := by rw [hwin]; simp
  simp only [hc, ↓reduceIte] at h
  obtain ⟨rfl, hm⟩ := h
  refine ⟨_, rfl, hm, ?_⟩
  show x.toNat = (win r)[0]!.val
  rw [hwin, ← hbx]; rfl


/-! ## Length-prefixed lists -/

theorem prefix_octs (r r1 : Rd) (w n : Nat) (hm : Moved r r1 w) (hw : w ≤ (win r).length)
    (hn : beOf 0 ((win r).take w) = n) (body : Tls.Bytes) (hb : body = octs ((win r1).take n))
    (hbl : body.length = n) :
    octs ((win r).take (w + n)) = Tls.be w body.length ++ body := by
  rw [take_moved hm hw, octs_append, hbl, ← hb]
  congr 1
  have := be_beOf ((win r).take w)
  rw [take_len r w hw, hn] at this
  exact this.symm

theorem listVec_parts {α : Type} (g : Tls.Grammar α) (lo hi w : Nat) (hwid : Tls.lenWidth hi = w)
    (pre : List U8) (xs : List α) (hx : (Tls.listVec ⟨lo, hi⟩ g).Parses (octs pre) xs) :
    octs pre = Tls.be w (xs.flatMap g.enc).length ++ xs.flatMap g.enc ∧ (∀ x ∈ xs, g.syn x) ∧
      lo ≤ (xs.flatMap g.enc).length ∧ (xs.flatMap g.enc).length ≤ hi := by
  obtain ⟨⟨hs, h1, h2⟩, he⟩ := hx
  refine ⟨?_, hs, h1, h2⟩
  rw [← he]; simp only [Tls.listVec, Tls.vec, hwid]

/-- The items of a list `list_of` read from `r1` after a length field of
`w` octets at `r`, as a valid `listVec` encoding. -/
theorem list_parse {α : Type} (g : Tls.Grammar α) (lo hi : Nat) (r r1 : Rd) (w n : Nat)
    (hwid : Tls.lenWidth hi = w) (hm : Moved r r1 w) (hw : w ≤ (win r).length)
    (hn : beOf 0 ((win r).take w) = n) (hlo : lo ≤ n) (hhi : n ≤ hi) (hw1 : Wf r1)
    (hk : n ≤ (win r1).length) (xs : List α) (hsyn : ∀ x ∈ xs, g.syn x)
    (hflat : xs.flatMap g.enc = octs ((win r1).take n)) :
    (Tls.listVec ⟨lo, hi⟩ g).Parses (octs ((win r).take (w + n))) xs := by
  have hbl : (xs.flatMap g.enc).length = n := by rw [hflat, octs_length, take_len r1 n hk]
  refine ⟨⟨hsyn, by rw [hbl]; exact hlo, by rw [hbl]; exact hhi⟩, ?_⟩
  rw [prefix_octs r r1 w n hm hw hn _ hflat hbl]
  simp only [Tls.listVec, Tls.vec, hwid]

/-- `read_list`: a length of `w` octets within `lo..hi`, then the items it covers. -/
theorem read_list_sound {T α : Type} (inst : tls.wire.Wire T) (g : Tls.Grammar α) (P : α → Prop)
    (rel : List U8 → T → α → Prop) (hs : Sound inst.read_from g P rel) (w : Usize) (h3 : w.val ≤ 3)
    (lo hi : Usize) (l h : Nat) (hlv : lo.val = l) (hhv : hi.val = h) (hwid : Tls.lenWidth h = w.val) :
    Sound (fun r => tls.read_list inst r w lo hi) (Tls.listVec ⟨l, h⟩ g)
      (fun xs => ∀ x ∈ xs, P x) (listIs g) := by
  subst hlv; subst hhv
  intro r hw
  have hl := win_length r hw
  unfold tls.read_list
  step with number_spec r w hw (by omega) as ⟨out, r1, h⟩
  split_ifs at h with hc1
  · obtain ⟨rfl, rfl⟩ := h
    err_simp
    exact ⟨0, by omega, moved_refl _, fun v hv => by cases hv⟩
  · obtain ⟨⟨v, rfl, hv⟩, hm, hlt⟩ := h
    have h24 := pow_le_24 w.val h3
    have hn : (UScalar.cast .Usize v).val = v.val := cast_usize_val v (by omega)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, within_eq]
    by_cases hw0 : (UScalar.cast .Usize v).val < lo.val ∨ hi.val < (UScalar.cast .Usize v).val
    · simp only [hw0, ↓reduceIte]
      err_simp
      exact ⟨w.val, by omega, hm, fun v hv => by cases hv⟩
    · simp only [hw0, ↓reduceIte, bind_ok]
      have hwf1 : Wf r1 := wf_moved hw hm (by omega)
      have hl1 : (win r1).length = (win r).length - w.val := length_moved hw hm (by omega)
      refine WP.spec_mono (list_of_sound inst g P rel hs r1 _ hwf1) ?_
      rintro ⟨out2, r2⟩ h2
      simp only [WP.uncurry'_pair] at h2 ⊢
      obtain ⟨k, hk, hm2, hl2⟩ := h2
      refine ⟨w.val + k, by omega, moved_trans hm hm2, fun l hl' => ?_⟩
      obtain ⟨hkn, xs, hxs, hlist, hflat⟩ := hl2 l hl'
      rw [hn] at hkn
      subst hkn
      rw [hn] at hw0
      refine ⟨xs, list_parse g lo.val hi.val r r1 w.val v.val hwid hm (by omega) hv.symm
        (by omega) (by omega) hwf1 hk xs (fun x hx => (hxs x hx).1) hflat,
        fun x hx => (hxs x hx).2, ?_⟩
      rw [hm.1] at hlist
      exact hlist

theorem read_list_complete {T α : Type} (inst : tls.wire.Wire T) (g : Tls.Grammar α) (Q : α → Prop)
    (rel : List U8 → T → α → Prop) (hc : Complete inst.read_from g Q rel)
    (hne : ∀ x, g.syn x → g.enc x ≠ []) (w : Usize) (h3 : w.val ≤ 3)
    (lo hi : Usize) (l h : Nat) (hlv : lo.val = l) (hhv : hi.val = h) (hwid : Tls.lenWidth h = w.val) (hhi : h < 256 ^ w.val) :
    Complete (fun r => tls.read_list inst r w lo hi) (Tls.listVec ⟨l, h⟩ g)
      (fun xs => ∀ x ∈ xs, Q x) (listIs g) := by
  subst hlv; subst hhv
  intro r hw pre tail xs hwin hx hq
  have hl := win_length r hw
  obtain ⟨hpre, hsyn, hlo, hle⟩ := listVec_parts g lo.val hi.val w.val hwid pre xs hx
  obtain ⟨hn, hlen, hbody⟩ := vec_back (win r) pre tail w.val _ hwin hpre (by omega)
  have hL : pre.length ≤ (win r).length := by rw [hwin, List.length_append]; omega
  unfold tls.read_list
  step with number_spec r w hw (by omega) as ⟨out, r1, h⟩
  have hc1 : ¬ (win r).length < w.val := by omega
  simp only [hc1, ↓reduceIte] at h
  obtain ⟨⟨v, rfl, hv⟩, hm, hlt⟩ := h
  have h24 := pow_le_24 w.val h3
  rw [hn] at hv
  have hcn : (UScalar.cast .Usize v).val = (xs.flatMap g.enc).length := by
    rw [cast_usize_val v (by omega), hv]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, within_eq]
  have hw0 : ¬ ((UScalar.cast .Usize v).val < lo.val ∨ hi.val < (UScalar.cast .Usize v).val) := by
    rw [hcn]; omega
  simp only [hw0, ↓reduceIte, bind_ok]
  have hwf1 : Wf r1 := wf_moved hw hm (by omega)
  have hl1 : (win r1).length = (win r).length - w.val := length_moved hw hm (by omega)
  refine WP.spec_mono (list_of_complete inst g Q rel hc r1 _ hwf1 xs
    (fun x hx => ⟨hsyn x hx, hq x hx, hne x (hsyn x hx)⟩) (by omega)
    (by rw [hcn, win_moved hm, hbody])) ?_
  rintro ⟨out2, r2⟩ h2
  simp only [WP.uncurry'_pair] at h2 ⊢
  obtain ⟨l, rfl, hm2, hlist⟩ := h2
  refine ⟨l, rfl, ?_, by rw [← hm.1]; exact hlist⟩
  have := moved_trans hm hm2
  rw [hcn, hlen] at this
  exact this

/-- `list`: a length of `w` octets, then the items it covers. -/
theorem list_sound {T α : Type} (inst : tls.wire.Wire T) (g : Tls.Grammar α) (P : α → Prop)
    (rel : List U8 → T → α → Prop) (hs : Sound inst.read_from g P rel) (w : Usize) (h3 : w.val ≤ 3)
    (hi : Nat) (hwid : Tls.lenWidth hi = w.val) (hhi : hi + 1 = 256 ^ w.val) :
    Sound (fun r => tls.wire.Reader.list inst r w) (Tls.listVec ⟨0, hi⟩ g)
      (fun xs => ∀ x ∈ xs, P x) (listIs g) := by
  intro r hw
  have hl := win_length r hw
  unfold tls.wire.Reader.list
  step with number_spec r w hw (by omega) as ⟨out, r1, h⟩
  split_ifs at h with hc1
  · obtain ⟨rfl, rfl⟩ := h
    err_simp
    exact ⟨0, by omega, moved_refl _, fun v hv => by cases hv⟩
  · obtain ⟨⟨v, rfl, hv⟩, hm, hlt⟩ := h
    have h24 := pow_le_24 w.val h3
    have hwf1 : Wf r1 := wf_moved hw hm (by omega)
    have hl1 := left_val r1 hwf1
    have hl1' : (win r1).length = (win r).length - w.val := length_moved hw hm (by omega)
    have hcast : (UScalar.cast .U64 (core.num.Usize.saturating_sub r1.end r1.at)).val =
        (win r).length - w.val := by rw [cast_u64_val, hl1, hl1']
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    unfold tls.wire.Reader.left
    simp only [bind_ok, lift]
    by_cases hc2 : (win r).length - w.val < v.val
    · have hgt : v > UScalar.cast .U64 (core.num.Usize.saturating_sub r1.end r1.at) := by
        show (UScalar.cast .U64 (core.num.Usize.saturating_sub r1.end r1.at)).val < v.val
        omega
      simp only [hgt, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
      exact ⟨w.val, by omega, hm, fun v hv => by cases hv⟩
    · have hgt : ¬ v > UScalar.cast .U64 (core.num.Usize.saturating_sub r1.end r1.at) := by
        show ¬ (UScalar.cast .U64 (core.num.Usize.saturating_sub r1.end r1.at)).val < v.val
        omega
      simp only [hgt, ↓reduceIte]
      have hn : (UScalar.cast .Usize v).val = v.val := cast_usize_val v (by omega)
      refine WP.spec_mono (list_of_sound inst g P rel hs r1 _ hwf1) ?_
      rintro ⟨out2, r2⟩ h2
      simp only [WP.uncurry'_pair] at h2 ⊢
      obtain ⟨k, hk, hm2, hl2⟩ := h2
      refine ⟨w.val + k, by omega, moved_trans hm hm2, fun l hl' => ?_⟩
      obtain ⟨hkn, xs, hxs, hlist, hflat⟩ := hl2 l hl'
      rw [hn] at hkn
      subst hkn
      refine ⟨xs, list_parse g 0 hi r r1 w.val v.val hwid hm (by omega) hv.symm
        (by omega) (by omega) hwf1 hk xs (fun x hx => (hxs x hx).1) hflat,
        fun x hx => (hxs x hx).2, ?_⟩
      rw [hm.1] at hlist
      exact hlist

theorem list_complete {T α : Type} (inst : tls.wire.Wire T) (g : Tls.Grammar α) (Q : α → Prop)
    (rel : List U8 → T → α → Prop) (hc : Complete inst.read_from g Q rel)
    (hne : ∀ x, g.syn x → g.enc x ≠ []) (w : Usize) (h3 : w.val ≤ 3)
    (hi : Nat) (hwid : Tls.lenWidth hi = w.val) (hhi : hi < 256 ^ w.val) :
    Complete (fun r => tls.wire.Reader.list inst r w) (Tls.listVec ⟨0, hi⟩ g)
      (fun xs => ∀ x ∈ xs, Q x) (listIs g) := by
  intro r hw pre tail xs hwin hx hq
  have hl := win_length r hw
  obtain ⟨hpre, hsyn, -, hle⟩ := listVec_parts g 0 hi w.val hwid pre xs hx
  obtain ⟨hn, hlen, hbody⟩ := vec_back (win r) pre tail w.val _ hwin hpre (by omega)
  have hL : pre.length ≤ (win r).length := by rw [hwin, List.length_append]; omega
  unfold tls.wire.Reader.list
  step with number_spec r w hw (by omega) as ⟨out, r1, h⟩
  have hc1 : ¬ (win r).length < w.val := by omega
  simp only [hc1, ↓reduceIte] at h
  obtain ⟨⟨v, rfl, hv⟩, hm, hlt⟩ := h
  have h24 := pow_le_24 w.val h3
  rw [hn] at hv
  have hwf1 : Wf r1 := wf_moved hw hm (by omega)
  have hl1 := left_val r1 hwf1
  have hl1' : (win r1).length = (win r).length - w.val := length_moved hw hm (by omega)
  have hcast : (UScalar.cast .U64 (core.num.Usize.saturating_sub r1.end r1.at)).val =
      (win r).length - w.val := by rw [cast_u64_val, hl1, hl1']
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  unfold tls.wire.Reader.left
  simp only [bind_ok, lift]
  have hgt : ¬ v > UScalar.cast .U64 (core.num.Usize.saturating_sub r1.end r1.at) := by
    show ¬ (UScalar.cast .U64 (core.num.Usize.saturating_sub r1.end r1.at)).val < v.val
    omega
  simp only [hgt, ↓reduceIte]
  have hcn : (UScalar.cast .Usize v).val = (xs.flatMap g.enc).length := by
    rw [cast_usize_val v (by omega), hv]
  refine WP.spec_mono (list_of_complete inst g Q rel hc r1 _ hwf1 xs
    (fun x hx => ⟨hsyn x hx, hq x hx, hne x (hsyn x hx)⟩) (by omega)
    (by rw [hcn, win_moved hm, hbody])) ?_
  rintro ⟨out2, r2⟩ h2
  simp only [WP.uncurry'_pair] at h2 ⊢
  obtain ⟨l, rfl, hm2, hlist⟩ := h2
  refine ⟨l, rfl, ?_, by rw [← hm.1]; exact hlist⟩
  have := moved_trans hm hm2
  rw [hcn, hlen] at this
  exact this

theorem u16_item_sound :
    Sound U16.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.u16G (fun _ => True) u16Is := by
  intro r hw; unfold U16.Insts.Fictionet_proto_tlsTlsWireWire.read_from; exact u16_sound r hw

theorem u16_item_complete :
    Complete U16.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.u16G (fun _ => True) u16Is := by
  intro r hw pre tail x hwin hx hq
  unfold U16.Insts.Fictionet_proto_tlsTlsWireWire.read_from; exact u16_complete r hw pre tail x hwin hx hq

theorem u8_item_sound :
    Sound U8.Insts.Fictionet_proto_tlsTlsWireWire.read_from u8G (fun _ => True) u8Is := by
  intro r hw; unfold U8.Insts.Fictionet_proto_tlsTlsWireWire.read_from; exact byte_sound r hw

theorem u8_item_complete :
    Complete U8.Insts.Fictionet_proto_tlsTlsWireWire.read_from u8G (fun _ => True) u8Is := by
  intro r hw pre tail x hwin hx hq
  unfold U8.Insts.Fictionet_proto_tlsTlsWireWire.read_from; exact byte_complete r hw pre tail x hwin hx hq

theorem u16_ne (x : UInt16) : Tls.u16G.enc x ≠ [] := by
  intro h; have := congrArg List.length h; simp [Tls.u16G, Tls.u16, be_length] at this

theorem u8_ne (x : UInt8) : u8G.enc x ≠ [] := by
  simp [u8G, Tls.certificateTypeG, Tls.u8]

theorem flatMap_u8 (xs : List UInt8) : xs.flatMap u8G.enc = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, ih]; rfl

theorem flatMap_u16_length (xs : List UInt16) : (xs.flatMap Tls.u16).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, ih, Tls.u16, be_length,
      List.length_cons]; omega

/-- `read_pairs`: a length of `w` octets, even and within `lo..hi`, then the
`uint16` values it covers. -/
theorem read_pairs_sound (w : Usize) (h3 : w.val ≤ 3) (lo hi : Usize) (l h : Nat) (hlv : lo.val = l) (hhv : hi.val = h)
    (hwid : Tls.lenWidth h = w.val) :
    Sound (fun r => tls.read_pairs r w lo hi) (Tls.u16Vec ⟨l, h⟩) (fun _ => True)
      (listIs Tls.u16G) := by
  subst hlv; subst hhv
  intro r hw
  have hl := win_length r hw
  unfold tls.read_pairs
  step with number_spec r w hw (by omega) as ⟨out, r1, h⟩
  split_ifs at h with hc1
  · obtain ⟨rfl, rfl⟩ := h
    err_simp
    exact ⟨0, by omega, moved_refl _, fun v hv => by cases hv⟩
  · obtain ⟨⟨v, rfl, hv⟩, hm, hlt⟩ := h
    have h24 := pow_le_24 w.val h3
    have hn : (UScalar.cast .Usize v).val = v.val := cast_usize_val v (by omega)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, pairs_eq]
    by_cases hw0 : (UScalar.cast .Usize v).val < lo.val ∨ hi.val < (UScalar.cast .Usize v).val ∨
        (UScalar.cast .Usize v).val % 2 ≠ 0
    · simp only [hw0, ↓reduceIte]
      err_simp
      exact ⟨w.val, by omega, hm, fun v hv => by cases hv⟩
    · simp only [hw0, ↓reduceIte, bind_ok]
      have hwf1 : Wf r1 := wf_moved hw hm (by omega)
      have hl1 : (win r1).length = (win r).length - w.val := length_moved hw hm (by omega)
      refine WP.spec_mono (list_of_sound _ Tls.u16G _ _ u16_item_sound r1 _ hwf1) ?_
      rintro ⟨out2, r2⟩ h2
      simp only [WP.uncurry'_pair] at h2 ⊢
      obtain ⟨k, hk, hm2, hl2⟩ := h2
      refine ⟨w.val + k, by omega, moved_trans hm hm2, fun l hl' => ?_⟩
      obtain ⟨hkn, xs, hxs, hlist, hflat⟩ := hl2 l hl'
      rw [hn] at hkn
      subst hkn
      rw [hn] at hw0
      have hp := list_parse Tls.u16G lo.val hi.val r r1 w.val v.val hwid hm (by omega) hv.symm
        (by omega) (by omega) hwf1 hk xs (fun x hx => (hxs x hx).1) hflat
      obtain ⟨⟨-, h1, h2⟩, he⟩ := hp
      refine ⟨xs, ⟨⟨h1, h2⟩, ?_⟩, trivial, ?_⟩
      · rw [← he]; rfl
      · rw [hm.1] at hlist; exact hlist

theorem read_pairs_complete (w : Usize) (h3 : w.val ≤ 3) (lo hi : Usize) (l h : Nat) (hlv : lo.val = l) (hhv : hi.val = h)
    (hwid : Tls.lenWidth h = w.val) (hhi : h < 256 ^ w.val) :
    Complete (fun r => tls.read_pairs r w lo hi) (Tls.u16Vec ⟨l, h⟩) (fun _ => True)
      (listIs Tls.u16G) := by
  subst hlv; subst hhv
  intro r hw pre tail xs hwin hx _
  have hl := win_length r hw
  have hx' : (Tls.listVec ⟨lo.val, hi.val⟩ Tls.u16G).Parses (octs pre) xs := by
    obtain ⟨⟨h1, h2⟩, he⟩ := hx
    exact ⟨⟨fun _ _ => trivial, h1, h2⟩, he⟩
  obtain ⟨hpre, -, hlo, hle⟩ := listVec_parts Tls.u16G lo.val hi.val w.val hwid pre xs hx'
  obtain ⟨hn, hlen, hbody⟩ := vec_back (win r) pre tail w.val _ hwin hpre (by omega)
  have hL : pre.length ≤ (win r).length := by rw [hwin, List.length_append]; omega
  have heven : (xs.flatMap Tls.u16G.enc).length % 2 = 0 := by
    show (xs.flatMap Tls.u16).length % 2 = 0
    rw [flatMap_u16_length]; omega
  unfold tls.read_pairs
  step with number_spec r w hw (by omega) as ⟨out, r1, h⟩
  have hc1 : ¬ (win r).length < w.val := by omega
  simp only [hc1, ↓reduceIte] at h
  obtain ⟨⟨v, rfl, hv⟩, hm, hlt⟩ := h
  have h24 := pow_le_24 w.val h3
  rw [hn] at hv
  have hcn : (UScalar.cast .Usize v).val = (xs.flatMap Tls.u16G.enc).length := by
    rw [cast_usize_val v (by omega), hv]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, pairs_eq]
  have hw0 : ¬ ((UScalar.cast .Usize v).val < lo.val ∨ hi.val < (UScalar.cast .Usize v).val ∨
      (UScalar.cast .Usize v).val % 2 ≠ 0) := by
    rw [hcn]; omega
  simp only [hw0, ↓reduceIte, bind_ok]
  have hwf1 : Wf r1 := wf_moved hw hm (by omega)
  have hl1 : (win r1).length = (win r).length - w.val := length_moved hw hm (by omega)
  refine WP.spec_mono (list_of_complete _ Tls.u16G _ _ u16_item_complete r1 _ hwf1 xs
    (fun x _ => ⟨trivial, trivial, u16_ne x⟩) (by omega)
    (by rw [hcn, win_moved hm, hbody])) ?_
  rintro ⟨out2, r2⟩ h2
  simp only [WP.uncurry'_pair] at h2 ⊢
  obtain ⟨l, rfl, hm2, hlist⟩ := h2
  refine ⟨l, rfl, ?_, by rw [← hm.1]; exact hlist⟩
  have := moved_trans hm hm2
  rw [hcn, hlen] at this
  exact this


/-! ## From the start of a slice -/

theorem wf_start (b : Slice U8) : Wf { bytes := b, «at» := 0#usize, «end» := Slice.len b } := by
  refine ⟨?_, ?_⟩
  · show (0#usize).val ≤ (Slice.len b).val; simp
  · show (Slice.len b).val ≤ b.val.length; rw [Slice.len_val]

theorem win_start (b : Slice U8) : win { bytes := b, «at» := 0#usize, «end» := Slice.len b } = b.val := by
  show seg b.val (0#usize).val (Slice.len b).val = b.val
  rw [Slice.len_val]
  simp [seg, Slice.length]

theorem octs_split (l : List U8) (A B : Tls.Bytes) (h : octs l = A ++ B) :
    ∃ l1 l2, l = l1 ++ l2 ∧ octs l1 = A ∧ octs l2 = B := by
  refine ⟨l.take A.length, l.drop A.length, (List.take_append_drop _ _).symm, ?_⟩
  have hs : octs l = octs (l.take A.length) ++ octs (l.drop A.length) := by
    rw [← octs_append, List.take_append_drop]
  rw [hs] at h
  have hlen : (octs (l.take A.length)).length = A.length := by
    have := congrArg List.length h
    simp only [List.length_append, octs_length, List.length_take, List.length_drop] at this ⊢
    omega
  exact List.append_inj h hlen

/-- Soundness from the start of a slice: what the reader reads is, at the
front of the slice, a valid encoding of a spec value related to it. -/
theorem top_sound {T α : Type} {f : Rd → Result (core.result.Result T tls.Error × Rd)}
    {g : Tls.Grammar α} {P : α → Prop} {rel : List U8 → T → α → Prop} (hs : Sound f g P rel)
    (b : Slice U8) :
    f { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r' => ∀ v, out = .Ok v →
      ∃ x, g.Parses (octs (b.val.take r'.at.val)) x ∧ P x ∧ rel b.val v x ⦄ := by
  refine WP.spec_mono (hs _ (wf_start b)) ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨k, hk, hm, hv⟩ := h
  intro v hv'
  obtain ⟨x, hx, hp, hr⟩ := hv v hv'
  have hat : r'.at.val = k := by rw [hm.2.2]; simp
  refine ⟨x, ?_, hp, hr⟩
  rw [hat, ← win_start b]; exact hx

/-- Completeness from the start of a slice. -/
theorem top_complete {T α : Type} {f : Rd → Result (core.result.Result T tls.Error × Rd)}
    {g : Tls.Grammar α} {Q : α → Prop} {rel : List U8 → T → α → Prop} (hc : Complete f g Q rel)
    (b : Slice U8) (x : α) (tail : List U8) (hx : g.syn x) (hq : Q x)
    (hb : octs b.val = g.enc x ++ octs tail) :
    f { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r' =>
      ∃ v, out = .Ok v ∧ rel b.val v x ∧ r'.at.val = b.length - tail.length ⦄ := by
  obtain ⟨l1, l2, hl, h1, h2⟩ := octs_split b.val _ _ hb
  have : l2 = tail := octs_inj h2
  subst this
  refine WP.spec_mono (hc _ (wf_start b) l1 l2 x (by rw [win_start]; exact hl) ⟨hx, h1.symm⟩ hq) ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨v, rfl, hm, hr⟩ := h
  refine ⟨v, rfl, hr, ?_⟩
  rw [hm.2.2]
  have := congrArg List.length hl
  simp only [List.length_append] at this
  simp [Slice.length]; omega

/-- Octets no front of which is a valid encoding are refused. -/
theorem top_unparsed {T α : Type} {f : Rd → Result (core.result.Result T tls.Error × Rd)}
    {g : Tls.Grammar α} {P : α → Prop} {rel : List U8 → T → α → Prop} (hs : Sound f g P rel)
    (b : Slice U8) (h : ∀ n x, ¬ g.Parses (octs (b.val.take n)) x) :
    f { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ := by
  refine WP.spec_mono (top_sound hs b) ?_
  rintro ⟨out, r'⟩ hs'
  simp only [WP.uncurry'_pair] at hs' ⊢
  cases out with
  | Ok v => obtain ⟨x, hx, -⟩ := hs' v rfl; exact absurd hx (h _ _)
  | Err e => exact ⟨e, rfl⟩


end TlsWireRead
