import FictionetProtoHttp3
import Library
import WireVarint

set_option autoImplicit false

/-! # The variable-length integer reader (RFC 9000 section 16)

QUIC's `Integer` reader, which every HTTP/3 reader uses, one octet at a
time, against `Wire.Varint.decode`, the reader of `Http3Spec.decodeVarint`.

* `byte_fresh`, `byte_more`: what one octet does to a reader that has no
  octet yet, or holds the first octets of an integer (`IntAt`): it gives
  the integer once its last octet is read, or holds one more octet.
* `decode_whole`, `decode_short`, `decode_cases`: `Wire.Varint.decode` on
  the octets of a whole integer, of a part of one, and what any read it
  makes is made of. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic Wire

namespace Http3Rfc

/-- An octet as the specs read it. -/
abbrev oct (b : U8) : UInt8 := ⟨b.bv⟩

/-- Octets as the specs read them. -/
abbrev octs (l : List U8) : List UInt8 := l.map oct

theorem octs_append (a b : List U8) : octs (a ++ b) = octs a ++ octs b := List.map_append

theorem toByte_oct (b : U8) : Wire.Octet.toByte (oct b) = b := rfl

theorem value_octs (l : List U8) : Wire.Varint.value (octs l) = beNat l := by
  simp only [Wire.Varint.value, List.map_map]
  have : (Octet.toByte ∘ oct : U8 → U8) = id := by funext b; rfl
  rw [this, List.map_id]

/-- The width in octets the first octet of an integer selects. -/
def widthOf (b : U8) : Nat := 2 ^ (b.val / 64)

theorem width_oct (b : U8) : Wire.Varint.width (oct b) = widthOf b := rfl

theorem widthOf_cases (b : U8) :
    widthOf b = 1 ∨ widthOf b = 2 ∨ widthOf b = 4 ∨ widthOf b = 8 := by
  have hb := b.hBounds
  have : b.val / 64 < 4 := by
    have : b.val < 256 := by scalar_tac
    omega
  unfold widthOf
  rcases (show b.val / 64 = 0 ∨ b.val / 64 = 1 ∨ b.val / 64 = 2 ∨ b.val / 64 = 3 by omega) with
    h | h | h | h <;> rw [h] <;> simp

theorem widthOf_pos (b : U8) : 1 ≤ widthOf b := by
  rcases widthOf_cases b with h | h | h | h <;> omega

theorem widthOf_le (b : U8) : widthOf b ≤ 8 := by
  rcases widthOf_cases b with h | h | h | h <;> omega

/-- The value the reader holds after the first octet `b` and then `t`: the
low six bits of `b`, then each octet of `t`. -/
def accOf (b : U8) (t : List U8) : Nat := b.val % 64 * 256 ^ t.length + beNat t

theorem accOf_nil (b : U8) : accOf b [] = b.val % 64 := by
  simp [accOf, beNat]

theorem accOf_snoc (b : U8) (t : List U8) (c : U8) :
    accOf b (t ++ [c]) = accOf b t * 256 + c.val := by
  simp only [accOf, List.length_append, List.length_singleton, beNat_append_byte, pow_succ]
  ring

theorem accOf_lt (b : U8) (t : List U8) : accOf b t < 64 * 256 ^ t.length := by
  have h1 := beNat_lt t
  have h2 : b.val % 64 < 64 := Nat.mod_lt _ (by decide)
  unfold accOf
  have : b.val % 64 * 256 ^ t.length + beNat t < (b.val % 64 + 1) * 256 ^ t.length := by
    rw [Nat.add_mul, one_mul]; omega
  calc _ < (b.val % 64 + 1) * 256 ^ t.length := this
    _ ≤ 64 * 256 ^ t.length := Nat.mul_le_mul_right _ (by omega)

/-- A whole integer, `b` then `t`, reads as the value the reader holds. -/
theorem decode_whole (b : U8) (t rest : List U8) (hw : t.length + 1 = widthOf b) :
    Wire.Varint.decode (octs (b :: t ++ rest)) = some (accOf b t, octs rest) := by
  simp only [List.cons_append, List.map_cons, Wire.Varint.decode, width_oct]
  have hlen : ¬ (oct b :: octs (t ++ rest)).length < widthOf b := by
    simp only [List.length_cons, List.length_map, List.length_append]; omega
  simp only [hlen, ↓reduceIte]
  have htake : (oct b :: octs (t ++ rest)).take (widthOf b) = octs (b :: t) := by
    rw [← hw, List.take_succ_cons, octs_append, List.take_left' (by simp)]
    rfl
  have hdrop : (oct b :: octs (t ++ rest)).drop (widthOf b) = octs rest := by
    rw [← hw, List.drop_succ_cons, octs_append, List.drop_left' (by simp)]
  rw [htake, hdrop, value_octs, beNat_cons]
  congr 2
  rw [← hw]
  have hb : b.val = b.val / 64 * 64 + b.val % 64 := by omega
  have hexp : 2 ^ (8 * (t.length + 1) - 2) = 64 * 256 ^ t.length := by
    rw [show 8 * (t.length + 1) - 2 = 6 + 8 * t.length by omega, pow_add, pow_mul]
    norm_num
  rw [hexp]
  have hlt := accOf_lt b t
  have : b.val * 256 ^ t.length + beNat t =
      b.val / 64 * (64 * 256 ^ t.length) + accOf b t := by
    unfold accOf
    conv_lhs => rw [hb]
    ring
  rw [this, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- A part of an integer is not a whole one. -/
theorem decode_short (b : U8) (t : List U8) (hw : t.length + 1 < widthOf b) :
    Wire.Varint.decode (octs (b :: t)) = none := by
  simp only [List.map_cons, Wire.Varint.decode, width_oct, List.length_cons, List.length_map]
  simp only [hw, ↓reduceIte]

/-- What any read is made of: a first octet, the rest of its width, and the
octets after it. -/
theorem decode_cases (l : List U8) (v : Nat) (r : List UInt8)
    (h : Wire.Varint.decode (octs l) = some (v, r)) :
    ∃ b t rest, l = b :: t ++ rest ∧ t.length + 1 = widthOf b ∧ v = accOf b t ∧
      r = octs rest := by
  cases l with
  | nil => simp [Wire.Varint.decode] at h
  | cons b l =>
    have hn : ¬ l.length + 1 < widthOf b := by
      intro hn
      have := decode_short b l hn
      rw [this] at h
      cases h
    refine ⟨b, l.take (widthOf b - 1), l.drop (widthOf b - 1), by simp, ?_, ?_⟩
    · have := widthOf_pos b
      simp only [List.length_take]
      omega
    · have hw : (l.take (widthOf b - 1)).length + 1 = widthOf b := by
        have := widthOf_pos b
        simp only [List.length_take]
        omega
      have hd := decode_whole b (l.take (widthOf b - 1)) (l.drop (widthOf b - 1)) hw
      rw [List.cons_append, List.take_append_drop] at hd
      rw [hd] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.symm, h.2.symm⟩

/-- A reader with no octet yet. -/
structure IntFresh (s : quic.varint.Integer) : Prop where
  have_ : s.have.val = 0
  given : s.given = false
  out : s.out = none

/-- A reader that holds the first octets of an integer, `b` and then `t`,
but not all of them. -/
structure IntAt (s : quic.varint.Integer) (b : U8) (t : List U8) : Prop where
  value : s.value.val = accOf b t
  have_ : s.have.val = t.length + 1
  width : s.width.val = widthOf b
  short : t.length + 1 < widthOf b
  given : s.given = false
  out : s.out = none

/-- After the octets `b` and then `t`: the reader gives the integer they
make, when they are all of it, or holds them. -/
def IntNext (s : quic.varint.Integer) (b : U8) (t : List U8) : Prop :=
  (t.length + 1 = widthOf b ∧ ∃ v : quic.varint.VarInt,
    s.out = some (.Ok (.Last v)) ∧ v.value.val = accOf b t ∧ v.width.val = widthOf b) ∨
  IntAt s b t

theorem empty_fresh : IntFresh quic.varint.Integer.EMPTY := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [quic.varint.Integer.EMPTY]

theorem parser_eq : quic.varint.VarInt.parser = ok quic.varint.Integer.EMPTY := rfl

theorem reset_eq (s : quic.varint.Integer) :
    quic.varint.Integer.Insts.Fictionet_codecParseParseVarIntFlaw.reset s =
      ok quic.varint.Integer.EMPTY := rfl

theorem default_eq :
    quic.varint.Integer.Insts.CoreDefaultDefault.default = ok quic.varint.Integer.EMPTY := rfl

theorem int_next_eq (s : quic.varint.Integer) :
    quic.varint.Integer.Insts.Fictionet_codecMachineSourceResultFedVarIntFlaw.next s =
      ok (s.out, { s with out := none }) := rfl

theorem u8_bne (x y : U8) : (x != y) = decide (x.val ≠ y.val) := by
  by_cases h : x.val = y.val
  · have := UScalar.eq_of_val_eq h
    subst this
    simp
  · have hne : x ≠ y := fun e => h (by rw [e])
    simp [hne, h]

theorem u8_max : UScalar.max UScalarTy.U8 = 255 := by
  simp [UScalarTy.numBits, U8.max, U8.numBits]

/-- `take` on a reader with no octet yet. -/
theorem take_fresh (s : quic.varint.Integer) (h0 : s.have = 0#u8) (b i2 i3 : U8)
    (hi2 : b >>> 6#i32 = ok i2) (hi3 : 1#u8 <<< i2 = ok i3) :
    quic.varint.Integer.take s b =
      if core.num.U8.saturating_add 0#u8 1#u8 != i3 then
        ok (none, { s with value := core.convert.num.FromU64U8.from (b &&& 63#u8), «have» := core.num.U8.saturating_add 0#u8 1#u8, width := i3 })
      else
        ok (some ⟨core.convert.num.FromU64U8.from (b &&& 63#u8), i3⟩,
          { s with value := core.convert.num.FromU64U8.from (b &&& 63#u8), «have» := core.num.U8.saturating_add 0#u8 1#u8, width := i3, given := true }) := by
  unfold quic.varint.Integer.take
  rw [h0]
  simp only [↓reduceIte, hi2, hi3, bind_ok, lift]
  rfl

/-- The first octet: it selects the width and gives the low six bits. -/
theorem byte_fresh (s : quic.varint.Integer) (hs : IntFresh s) (b : U8) :
    ∃ s', quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte s b = ok s' ∧
      IntNext s' b [] := by
  have h0 : s.have = 0#u8 := UScalar.eq_of_val_eq hs.have_
  obtain ⟨i2, hi2, hi2v, -⟩ := Library.ok_of_spec
    (U8.ShiftRight_IScalar_spec b 6#i32 (by decide) (by decide))
  have hi2v' : i2.val = b.val / 64 := by rw [hi2v]; simp [Nat.shiftRight_eq_div_pow]
  have hi2lt : i2.val < 8 := by
    have : b.val < 256 := by scalar_tac
    omega
  obtain ⟨i3, hi3, hi3v, -⟩ := Library.ok_of_spec (U8.ShiftLeft_spec (1#u8) i2 hi2lt)
  have hi3v' : i3.val = widthOf b := by
    rw [hi3v, hi2v']
    unfold widthOf
    have hw := widthOf_le b
    unfold widthOf at hw
    have h1 : (1#u8).val = 1 := rfl
    rw [h1, Nat.one_shiftLeft]
    exact Nat.mod_eq_of_lt (by simp [U8.size, U8.numBits]; omega)
  have hand : (core.convert.num.FromU64U8.from (b &&& 63#u8)).val = b.val % 64 := by
    rw [core.convert.num.FromU64U8.from_val_eq, UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod b.val 6
  have hsat : (core.num.U8.saturating_add 0#u8 1#u8).val = 1 := by
    rw [core.num.U8.saturating_add_val_eq, u8_max]
    rfl
  have hbyte : ∀ c : Bool, (core.num.U8.saturating_add 0#u8 1#u8 != i3) = c →
      quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte s b =
        if c then
          ok { s with value := core.convert.num.FromU64U8.from (b &&& 63#u8), «have» := core.num.U8.saturating_add 0#u8 1#u8, width := i3 }
        else
          ok { s with value := core.convert.num.FromU64U8.from (b &&& 63#u8), «have» := core.num.U8.saturating_add 0#u8 1#u8, width := i3, given := true, out := some (.Ok (.Last ⟨core.convert.num.FromU64U8.from (b &&& 63#u8), i3⟩)) } := by
    intro c hc
    simp only [quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte,
      quic.varint.Integer.Insts.Fictionet_codecParseBytewise.full, hs.given, hs.out,
      Bool.false_eq_true, ↓reduceIte, core.option.Option.is_some, Option.isSome_none, bind_ok,
      take_fresh s h0 b i2 i3 hi2 hi3, hc]
    cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] <;> rfl
  rcases (show widthOf b = 1 ∨ 1 < widthOf b by have := widthOf_pos b; omega) with hw | hw
  · have hc : (core.num.U8.saturating_add 0#u8 1#u8 != i3) = false := by
      rw [u8_bne, hsat, hi3v', hw]; decide
    refine ⟨_, hbyte false hc, Or.inl ⟨by simp [hw], _, rfl, ?_, ?_⟩⟩
    · simp [hand, accOf_nil]
    · simp [hi3v']
  · have hc : (core.num.U8.saturating_add 0#u8 1#u8 != i3) = true := by
      rw [u8_bne, hsat, hi3v']; simp; omega
    exact ⟨_, hbyte true hc, Or.inr ⟨by simp [hand, accOf_nil], by simp [hsat], by simp [hi3v'],
      by simp; omega, hs.given, hs.out⟩⟩

/-- A further octet: it is appended to the value. -/
theorem byte_more (s : quic.varint.Integer) (b : U8) (t : List U8) (hs : IntAt s b t)
    (c : U8) :
    ∃ s', quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte s c = ok s' ∧
      IntNext s' b (t ++ [c]) := by
  have hne0 : ¬ s.have = 0#u8 := by
    intro h
    have h1 := hs.have_
    rw [h] at h1
    have h0 : (0#u8).val = 0 := rfl
    omega
  have hshort := hs.short
  have hwle := widthOf_le b
  have hvlt : s.value.val < 2 ^ 54 := by
    rw [hs.value]
    have := accOf_lt b t
    have hp : 64 * 256 ^ t.length ≤ 2 ^ 54 := by
      have : t.length ≤ 6 :=
        Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_le hshort hwle))
      calc 64 * 256 ^ t.length ≤ 64 * 256 ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
            (by decide) this)
        _ = 2 ^ 54 := by norm_num
    exact Nat.lt_of_lt_of_le this hp
  obtain ⟨i2, hi2, hi2v, -⟩ := Library.ok_of_spec
    (U64.ShiftLeft_IScalar_spec s.value 8#i32 (by decide) (by decide))
  have hi2v' : i2.val = s.value.val * 256 := by
    rw [hi2v]
    simp only [Nat.shiftLeft_eq]
    have : (8#i32).toNat = 8 := rfl
    rw [this]
    exact Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)
  have hor : (i2 ||| core.convert.num.FromU64U8.from c).val = accOf b (t ++ [c]) := by
    rw [UScalar.val_or, core.convert.num.FromU64U8.from_val_eq, hi2v', accOf_snoc, ← hs.value]
    have hc : c.val < 2 ^ 8 := by scalar_tac
    rw [show s.value.val * 256 = s.value.val <<< 8 by simp [Nat.shiftLeft_eq]]
    exact (Nat.shiftLeft_add_eq_or_of_lt hc _).symm
  have hsat : (core.num.U8.saturating_add s.have 1#u8).val = t.length + 2 := by
    rw [core.num.U8.saturating_add_val_eq, hs.have_, u8_max]
    have : (1#u8).val = 1 := rfl
    rw [this]
    omega
  have htake : quic.varint.Integer.take s c =
      if core.num.U8.saturating_add s.have 1#u8 != s.width then
        ok (none, { s with value := i2 ||| core.convert.num.FromU64U8.from c, «have» := core.num.U8.saturating_add s.have 1#u8, width := s.width })
      else
        ok (some ⟨i2 ||| core.convert.num.FromU64U8.from c, s.width⟩,
          { s with value := i2 ||| core.convert.num.FromU64U8.from c, «have» := core.num.U8.saturating_add s.have 1#u8, width := s.width, given := true }) := by
    unfold quic.varint.Integer.take
    simp only [hne0, ↓reduceIte, hi2, bind_ok, lift]
    rfl
  have hbyte : ∀ k : Bool, (core.num.U8.saturating_add s.have 1#u8 != s.width) = k →
      quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte s c =
        if k then
          ok { s with value := i2 ||| core.convert.num.FromU64U8.from c, «have» := core.num.U8.saturating_add s.have 1#u8, width := s.width }
        else
          ok { s with value := i2 ||| core.convert.num.FromU64U8.from c, «have» := core.num.U8.saturating_add s.have 1#u8, width := s.width, given := true, out := some (.Ok (.Last ⟨i2 ||| core.convert.num.FromU64U8.from c, s.width⟩)) } := by
    intro k hk
    simp only [quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte,
      quic.varint.Integer.Insts.Fictionet_codecParseBytewise.full, hs.given, hs.out,
      Bool.false_eq_true, ↓reduceIte, core.option.Option.is_some, Option.isSome_none, bind_ok,
      htake, hk]
    cases k <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] <;> rfl
  by_cases hw : t.length + 2 = widthOf b
  · have hk : (core.num.U8.saturating_add s.have 1#u8 != s.width) = false := by
      rw [u8_bne, hsat, hs.width, hw]; simp
    exact ⟨_, hbyte false hk, Or.inl ⟨by simp; omega, _, rfl, hor, hs.width⟩⟩
  · have hk : (core.num.U8.saturating_add s.have 1#u8 != s.width) = true := by
      rw [u8_bne, hsat, hs.width]; simp; omega
    exact ⟨_, hbyte true hk, Or.inr ⟨hor, by simp [hsat], hs.width, by simp; omega, hs.given,
      hs.out⟩⟩

end Http3Rfc
