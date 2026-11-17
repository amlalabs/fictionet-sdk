module

public import FictionetCore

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
    (p : piece.Piece B) : piece.Piece.buffer inst p = ok p.bytes := rfl

def length {B : Type} : byte_stream.octets.Octets B → Usize
  | .Range p => core.num.Usize.saturating_sub p.end p.start
  | .Short s => s.len

theorem piece_len_spec {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (p : piece.Piece B) :
    piece.Piece.len inst p = ok (core.num.Usize.saturating_sub p.end p.start) := rfl

theorem short_len_spec (s : byte_stream.octets.Short) :
    byte_stream.octets.Short.impl.len s = ok s.len := rfl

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

end OctetsProofs
