module

public import FictionetCore
import all Aeneas.Std.Scalar.SaturatingOps
import all FictionetCore.Groups.byte_stream_octets_Octets_backing_len
import all FictionetCore.Groups.byte_stream_octets_Octets_len
import all FictionetCore.Groups.byte_stream_octets_Octets_normalize_bounds
import all FictionetCore.Groups.byte_stream_octets_SHORT
import all FictionetCore.Groups.byte_stream_octets_Short_impl_len
import all FictionetCore.Groups.byte_stream_octets_Short_keep
import all FictionetCore.Groups.piece_Piece_buffer
import all FictionetCore.Groups.piece_Piece_len
import all FictionetCore.Groups.piece_Piece_normalize_bounds

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core

namespace OctetsProofs

/-- The buffer implementation supplied by the world exposes this immutable
slice. Allocation size and ownership lifetime are separate obligations of
that implementation; AsRef alone does not establish either. -/
def BufferView {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (view : B → Slice U8) : Prop := ∀ b, inst.as_ref b = ok (view b)

theorem piece_buffer_spec {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (p : piece.Piece B) : piece.Piece.buffer inst p = ok p.bytes := by rfl

def length {B : Type} : byte_stream.octets.Octets B → Usize
  | .Range p => core.num.Usize.saturating_sub p.end p.start
  | .Short s => s.len

theorem piece_len_spec {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (p : piece.Piece B) :
    piece.Piece.len inst p = ok (core.num.Usize.saturating_sub p.end p.start) := by rfl

theorem short_len_spec (s : byte_stream.octets.Short) :
    byte_stream.octets.Short.impl.len s = ok s.len := by rfl

theorem len_spec {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (s : byte_stream.octets.Octets B) :
    byte_stream.octets.Octets.len inst s = ok (length s) := by
  cases s <;> simp [byte_stream.octets.Octets.len, length, piece_len_spec, short_len_spec]

/-- Backing length is independent of a range's current start and end. -/
def backing {B : Type} (view : B → Slice U8) : byte_stream.octets.Octets B → Nat
  | .Range p => (view p.bytes).val.length
  | .Short _ => 0

/-- Every translated call returns the length of the exposed backing buffer,
or zero for inline storage. No assumption is made about the range bounds. -/
theorem backing_len_spec {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (view : B → Slice U8) (law : BufferView inst view) (s : byte_stream.octets.Octets B) :
    ∃ n, byte_stream.octets.Octets.backing_len inst s = ok n ∧ n.val = backing view s := by
  cases s with
  | Range p =>
    refine ⟨Slice.len (view p.bytes), ?_, ?_⟩
    · simp [byte_stream.octets.Octets.backing_len, piece_buffer_spec, law p.bytes]
    · simp [backing, Slice.len]
  | Short s => exact ⟨0#usize, rfl, rfl⟩

theorem range_backing_unchanged {B : Type} (view : B → Slice U8)
    (p : piece.Piece B) (start stop : Usize) :
    backing view (.Range { p with start := start, «end» := stop }) =
      backing view (.Range p) := rfl

#print axioms backing_len_spec

/-! ## Putting a value's bounds inside its storage (`normalize_bounds`)

The Lean type of `Octets` admits values core's API never builds: a range
whose `start` or `end` lies past its buffer or `end < start`, a `Short`
whose `len` exceeds its places. For those `len` is not the count of the
octets the value shows. A machine calls `normalize_bounds` on what crosses
its port; it keeps the octets and the backing buffer and makes `len` their
count. -/

/-- The octets a value shows: a range's octets from `start`, at most
`end - start` of them, or a short value's first `len` places. -/
def contents {B : Type} (view : B → Slice U8) : byte_stream.octets.Octets B → List U8
  | .Range p => ((view p.bytes).val.drop p.start.val).take (p.end.val - p.start.val)
  | .Short s => s.octets.val.take s.len.val

/-- A value lies inside its storage: a range's `start ≤ end ≤` the buffer's
length, a short value's `len` inside its places. -/
def Formed {B : Type} (view : B → Slice U8) : byte_stream.octets.Octets B → Prop
  | .Range p => p.start.val ≤ p.end.val ∧ p.end.val ≤ (view p.bytes).val.length
  | .Short s => s.len.val ≤ s.octets.val.length

theorem usize_saturating_sub_val (a b : Usize) :
    (core.num.Usize.saturating_sub a b).val = a.val - b.val := by
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub]
  have h := a.hBounds
  simp only [UScalar.val, BitVec.toNat_ofNat] at h ⊢
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- Clamping both ends of a range to the list, the start first, keeps
what the range shows. -/
theorem clip_take {α : Type} (L : List α) (s e : Nat) :
    (L.drop (min s L.length)).take (max (min e L.length) (min s L.length) - min s L.length) =
      (L.drop s).take (e - s) := by
  by_cases h : L.length ≤ s
  · rw [Nat.min_eq_right h, List.drop_eq_nil_of_le (Nat.le_refl _),
      List.drop_eq_nil_of_le h]
    simp
  · have hs : min s L.length = s := Nat.min_eq_left (by omega)
    rw [hs, List.take_eq_take_iff, List.length_drop]
    omega

/-- A range with the same buffer and both ends clamped, the start first. -/
theorem range_clamped {B : Type} (view : B → Slice U8) (p q : piece.Piece B)
    (hb : q.bytes = p.bytes)
    (hs : q.start.val = min p.start.val (view p.bytes).val.length)
    (he : q.end.val = max (min p.end.val (view p.bytes).val.length)
      (min p.start.val (view p.bytes).val.length)) :
    contents view (.Range q) = contents view (.Range p) ∧
      backing view (.Range q) = backing view (.Range p) ∧
      Formed view (.Range q) ∧
      (length (.Range q)).val = (contents view (.Range q)).length ∧
      (Formed view (.Range p) → (.Range q : byte_stream.octets.Octets B) = .Range p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [contents, hb, hs, he]
    exact clip_take _ _ _
  · simp only [backing, hb]
  · simp only [Formed, hb, hs, he]
    omega
  · simp only [length, contents, usize_saturating_sub_val, List.length_take, List.length_drop,
      hb, hs, he]
    omega
  · intro hf
    simp only [Formed] at hf
    obtain ⟨b, s, e⟩ := p
    obtain ⟨b', s', e'⟩ := q
    simp only at hb hs he hf
    subst hb
    have h1 : s' = s := UScalar.eq_of_val_eq (by rw [hs]; omega)
    have h2 : e' = e := UScalar.eq_of_val_eq (by rw [he]; omega)
    rw [h1, h2]

/-- `normalize_bounds` keeps the octets a value shows and its backing
buffer, and leaves it formed, so `len` is the count of its octets. A formed
value is left as it is. -/
theorem normalize_bounds_spec {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (view : B → Slice U8) (law : BufferView inst view) (o : byte_stream.octets.Octets B) :
    ∃ o', byte_stream.octets.Octets.normalize_bounds inst o = ok o' ∧
      contents view o' = contents view o ∧ backing view o' = backing view o ∧
      Formed view o' ∧ (length o').val = (contents view o').length ∧
      (Formed view o → o' = o) := by
  cases o with
  | Range p =>
    have hc := Slice.len_val (view p.bytes)
    simp only [byte_stream.octets.Octets.normalize_bounds, piece.Piece.normalize_bounds,
      law p.bytes, bind_ok]
    by_cases h1 : p.start > Slice.len (view p.bytes) <;>
      by_cases h2 : p.end > Slice.len (view p.bytes) <;>
      simp only [h1, h2, ite_true, ite_false, bind_ok] <;>
      (try split) <;>
      (try simp only [bind_ok]) <;>
      refine ⟨_, rfl, ?_⟩ <;>
      refine range_clamped view p _ ?_ ?_ ?_ <;>
      simp only [gt_iff_lt, UScalar.lt_equiv, Slice.length, not_lt] at * <;>
      omega
  | Short s =>
    have h64 : byte_stream.octets.SHORT.val = 64 := by simp [byte_stream.octets.SHORT]
    have hl : s.octets.val.length = byte_stream.octets.SHORT.val := by
      rw [s.octets.property]; simp [byte_stream.octets.SHORT]
    simp only [byte_stream.octets.Octets.normalize_bounds, short_len_spec,
      byte_stream.octets.Short.keep, bind_ok]
    split
    · rename_i h
      simp only [bind_ok]
      refine ⟨_, rfl, ?_⟩
      simp only [UScalar.lt_equiv] at h
      refine ⟨rfl, rfl, ?_, ?_, fun _ => rfl⟩
      · simp only [Formed]
        omega
      · simp only [length, contents, List.length_take]
        omega
    · rename_i h
      simp only [bind_ok]
      refine ⟨_, rfl, ?_⟩
      simp only [UScalar.lt_equiv, Nat.not_lt] at h
      refine ⟨?_, rfl, ?_, ?_, ?_⟩
      · simp only [contents]
        rw [List.take_eq_take_iff]
        omega
      · simp only [Formed]
        omega
      · simp only [length, contents, List.length_take]
        omega
      · simp only [Formed]
        intro hf
        have : s.len = byte_stream.octets.SHORT := UScalar.eq_of_val_eq (by omega)
        rw [← this]

#print axioms normalize_bounds_spec

end OctetsProofs
