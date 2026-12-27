import Http3Proofs.Effect.Integer
import Http3Proofs.Effect.Constants

set_option autoImplicit false

/-! # Parts every reader proof uses

* `IntOn s p`: the integer reader `s` holds the octets `p` of an integer
  that is not complete (none, when `p` is empty); `int_step` is one octet.
* `checked_add` and `foldlM` helpers. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire

namespace Http3Rfc

/-- The integer reader `s` holds the octets `p`, which are not yet a whole
integer. -/
def IntOn (s : quic.varint.Integer) : List U8 → Prop
  | [] => IntFresh s
  | b :: t => IntAt s b t

theorem intOn_out {s : quic.varint.Integer} {p : List U8} (h : IntOn s p) : s.out = none := by
  cases p with
  | nil => exact h.out
  | cons b t => exact h.out

theorem intOn_short {s : quic.varint.Integer} {p : List U8} (h : IntOn s p) :
    Wire.Varint.decode (octs p) = none ∧ p.length < 8 := by
  cases p with
  | nil => exact ⟨rfl, by simp⟩
  | cons b t =>
    have hs := h.short
    have := widthOf_le b
    exact ⟨decode_short b t hs, by simp; omega⟩

theorem empty_on : IntOn quic.varint.Integer.EMPTY [] := empty_fresh

/-- A completed variable-length integer step from `int_step`. -/
structure IntStepDone (s' : quic.varint.Integer) (p : List U8) (c : U8) where
  varint : quic.varint.VarInt
  out_eq : s'.out = some (.Ok (.Last varint))
  dec_eq : Wire.Varint.decode (octs (p ++ [c])) = some (varint.value.val, [])
  width_eq : varint.width.val = (p ++ [c]).length

/-- One octet more: the integer is still not whole, or it is whole and given,
with the value and width `decode` reads. -/
theorem int_step (s : quic.varint.Integer) (p : List U8) (hs : IntOn s p) (c : U8) :
    ∃ s', quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte s c = ok s' ∧
      ((IntOn s' (p ++ [c]) ∧ s'.out = none) ∨ Nonempty (IntStepDone s' p c)) := by
  cases p with
  | nil =>
    obtain ⟨s', h, hn⟩ := byte_fresh s hs c
    refine ⟨s', h, ?_⟩
    rcases hn with ⟨hd⟩ | hat
    · right
      obtain ⟨hd⟩ := hd
      exact ⟨{
        varint := hd.varint
        out_eq := hd.out_eq
        dec_eq := by
          have := decode_whole c [] [] hd.width_eq
          simpa [hd.val_eq] using this
        width_eq := by simp [hd.varint_width, ← hd.width_eq]
      }⟩
    · exact Or.inl ⟨hat, hat.out⟩
  | cons b t =>
    obtain ⟨s', h, hn⟩ := byte_more s b t hs c
    refine ⟨s', h, ?_⟩
    rcases hn with ⟨hd⟩ | hat
    · right
      obtain ⟨hd⟩ := hd
      exact ⟨{
        varint := hd.varint
        out_eq := hd.out_eq
        dec_eq := by
          have := decode_whole b (t ++ [c]) [] hd.width_eq
          simpa [hd.val_eq] using this
        width_eq := by simp [hd.varint_width, ← hd.width_eq]
      }⟩
    · exact Or.inl ⟨hat, hat.out⟩

theorem clear_out (i : quic.varint.Integer) (h : i.out = none) : { i with out := none } = i := by
  cases i; simp_all

theorem usize_succ (n : Usize) (h : n.val < Usize.max) :
    ∃ m : Usize, Usize.checked_add n 1#usize = some m ∧ m.val = n.val + 1 := by
  have hc := Usize.checked_add_bv_spec n 1#usize
  split at hc
  · rename_i m hm
    exact ⟨m, hm, hc.2.1⟩
  · have : (1#usize).val = 1 := rfl
    omega

theorem usize_big : 2 ^ 32 - 1 ≤ Usize.max := by
  cases System.Platform.numBits_eq <;> simp [Usize.max, Usize.numBits, *]

/-- Octets given to a reader that ignores them leave it as it is. -/
theorem foldlM_stays {S : Type} (f : S → U8 → Result S) (s : S) (hs : ∀ b, f s b = ok s)
    (l : List U8) : l.foldlM f s = ok s := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [List.foldlM_cons, hs b, ih]

theorem foldlM_step {S : Type} (f : S → U8 → Result S) (s s' : S) (b : U8) (l : List U8)
    (h : f s b = ok s') : (b :: l).foldlM f s = l.foldlM f s' := by
  simp [List.foldlM_cons, h]

theorem drop_len_append (p q : List U8) : (p ++ q).drop p.length = q := by simp

end Http3Rfc
