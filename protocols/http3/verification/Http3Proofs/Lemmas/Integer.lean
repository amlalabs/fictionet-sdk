import FictionetProtoHttp3
import Library
import WireVarint

set_option autoImplicit false

/-! # Pure facts about the variable-length integer wire format (RFC 9000 section 16)

Spec-side facts about `Wire.Varint.decode` and the state predicates for QUIC's
`Integer` reader (`IntFresh`, `IntAt`, `IntDone`, `IntNext`). The translated
function effect lemmas live in `Http3Proofs/Effect/Integer.lean`. -/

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

/-- The parts of a decoded variable-length integer. -/
structure DecodedVarint (l : List U8) (v : Nat) (r : List UInt8) where
  head : U8
  tail : List U8
  rest : List U8
  list_eq : l = head :: tail ++ rest
  width_eq : tail.length + 1 = widthOf head
  val_eq : v = accOf head tail
  rest_eq : r = octs rest

/-- What any read is made of: a first octet, the rest of its width, and the
octets after it. -/
theorem decode_cases (l : List U8) (v : Nat) (r : List UInt8)
    (h : Wire.Varint.decode (octs l) = some (v, r)) :
    Nonempty (DecodedVarint l v r) := by
  cases l with
  | nil => simp [Wire.Varint.decode] at h
  | cons b l =>
    have hn : ¬ l.length + 1 < widthOf b := by
      intro hn
      have := decode_short b l hn
      rw [this] at h
      cases h
    have hw : (l.take (widthOf b - 1)).length + 1 = widthOf b := by
      have := widthOf_pos b
      simp only [List.length_take]
      omega
    have hd := decode_whole b (l.take (widthOf b - 1)) (l.drop (widthOf b - 1)) hw
    rw [List.cons_append, List.take_append_drop] at hd
    rw [hd] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨{
      head := b
      tail := l.take (widthOf b - 1)
      rest := l.drop (widthOf b - 1)
      list_eq := by simp
      width_eq := hw
      val_eq := h.1.symm
      rest_eq := h.2.symm
    }⟩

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

/-- A reader that has just completed an integer from `b` and then `t`. -/
structure IntDone (s : quic.varint.Integer) (b : U8) (t : List U8) where
  width_eq : t.length + 1 = widthOf b
  varint : quic.varint.VarInt
  out_eq : s.out = some (.Ok (.Last varint))
  val_eq : varint.value.val = accOf b t
  varint_width : varint.width.val = widthOf b

/-- After the octets `b` and then `t`: the reader gives the integer they
make, when they are all of it, or holds them. -/
def IntNext (s : quic.varint.Integer) (b : U8) (t : List U8) : Prop :=
  Nonempty (IntDone s b t) ∨ IntAt s b t

theorem u8_bne (x y : U8) : (x != y) = decide (x.val ≠ y.val) := by
  by_cases h : x.val = y.val
  · have := UScalar.eq_of_val_eq h
    subst this
    simp
  · have hne : x ≠ y := fun e => h (by rw [e])
    simp [hne, h]

theorem u8_max : UScalar.max UScalarTy.U8 = 255 := by
  simp [UScalarTy.numBits, U8.max, U8.numBits]

end Http3Rfc
