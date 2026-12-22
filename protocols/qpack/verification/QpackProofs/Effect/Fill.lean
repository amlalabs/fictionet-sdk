module

public import QpackProofs.Effect.String
public import QpackProofs.Effect.Static
public import HpackProofs.Effect.TableEvict
import all FictionetProtoQpack.Groups.decoder_fill
import all FictionetProtoQpack.Groups.decoder_piece_length

@[expose] public section

set_option autoImplicit false

/-! # Where a line's or an entry's octets come from

A `decoder.Piece` names the octets of a name or a value: a slice of the
static table's octets, cells of the dynamic table's ring, or a string
literal on the wire. `PieceHolds wire t piece s`: those octets are the string
`s`. `fill_spec`: `fill` writes exactly `s`. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Library
open fictionet_proto_qpack

namespace QpackRefines

variable {O R S H LO LL : Type} [so : HpackRefines.Store O U8]
  [sr : HpackRefines.Store R fictionet_proto_hpack.table.Row] [ss : HpackRefines.Store S U8]
  [sh : HpackRefines.Store H decoder.Held] [lo : HpackRefines.Store LO U8]
  [ll : HpackRefines.Store LL decoder.Line]

def PieceHolds (wire : List U8) (t : fictionet_proto_hpack.table.Table O R) :
    decoder.Piece → List UInt8 → Prop
  | .Fixed start length, s => start.val + length.val ≤ 2026 ∧ fixedOctets start.val length.val = s
  | .Ring start length, s => start.val < (so.view t.octets).length ∧ length.val ≤ (so.view t.octets).length ∧
      octs (HpackRefines.Ring.read (so.view t.octets).val start.val length.val) = s
  | .Wire text, s => TextHolds wire text s

theorem fixedOctets_length {start length : Nat} (h : start + length ≤ 2026) :
    (fixedOctets start length).length = length := by
  have : qpack.STATIC_BYTES.val.length = 2026 := qpack.STATIC_BYTES.property
  simp [fixedOctets, octs]
  omega

omit sr in
theorem piece_length_spec {wire : List U8} {t : fictionet_proto_hpack.table.Table O R}
    {piece : decoder.Piece} {s : List UInt8} (h : PieceHolds wire t piece s) :
    ∃ n, decoder.piece_length piece = ok n ∧ n.val = s.length := by
  cases piece with
  | Fixed start length =>
    obtain ⟨hb, rfl⟩ := h
    exact ⟨length, rfl, (fixedOctets_length hb).symm⟩
  | Ring start length =>
    obtain ⟨_, _, rfl⟩ := h
    refine ⟨length, rfl, ?_⟩
    simp [octs, HpackRefines.Ring.length_read]
  | Wire text =>
    exact ⟨text.length, rfl, h.2.2.1⟩

theorem dataOf_length {block : List U8} {start stop : Nat} (_h1 : start ≤ stop)
    (h2 : stop ≤ block.length) : (dataOf block start stop).length = stop - start := by
  simp [dataOf, octs]; omega

/-- `fill` writes a piece's octets. -/
theorem fill_spec (piece : decoder.Piece) (wire : Slice U8) (t : fictionet_proto_hpack.table.Table O R)
    («to» : Slice U8) (s : List UInt8) (h : PieceHolds wire.val t piece s)
    (hl : «to».length = s.length) :
    ∃ to', decoder.fill so.r so.m sr.r sr.m piece wire t «to» = ok to' ∧ octs to'.val = s := by
  unfold decoder.fill
  cases piece with
  | Fixed start length =>
    obtain ⟨hb, rfl⟩ := h
    have hlen := fixedOctets_length hb
    simp only
    obtain ⟨e, he, hev⟩ := ok_of_spec (Usize.add_spec (x := start) (y := length)
      (by have := (2026#usize).hmax; scalar_tac))
    simp only [he, bind_ok]
    obtain ⟨sl, hsl, hslv, hsll⟩ := ok_of_spec (Array.index_SliceIndexRangeUsizeSlice.step
      qpack.STATIC_BYTES { start, «end» := e } (by scalar_tac) (by
        have : (2026#usize).val = 2026 := rfl
        scalar_tac))
    simp only [hsl, bind_ok]
    obtain ⟨c, hc, hcv⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec
      core.marker.CopyU8 «to» sl (by rw [hl, hlen]; simp at hsll; scalar_tac))
    refine ⟨c, hc, ?_⟩
    rw [hcv, hslv]
    simp only [fixedOctets, List.slice, hev]
    simp
  | Ring start length =>
    obtain ⟨hs, hle, rfl⟩ := h
    obtain ⟨to', hr, hv⟩ := ok_of_spec (HpackRefines.table_read_spec t start «to» hs (by
      rw [hl]; simp [octs, HpackRefines.Ring.length_read]; exact hle))
    refine ⟨to', hr, ?_⟩
    rw [hv, hl]
    simp [octs, HpackRefines.Ring.length_read]
  | Wire text =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only
    cases hh : text.huffman with
    | true =>
      rw [hh] at h4
      simp only [↓reduceIte] at h4 ⊢
      exact huffman_copy_spec wire text.start text.end «to» s h1 h2 h4 hl
    | false =>
      rw [hh] at h4
      simp only [Bool.false_eq_true, ↓reduceIte] at h4 ⊢
      obtain ⟨sl, hsl, hslv, hsll⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
          { start := text.start, «end» := text.end } wire h1 h2)
      simp only [Slice.index_SliceIndexRangeUsizeSliceInst, hsl, bind_ok]
      have hd := dataOf_length h1 h2
      obtain ⟨c, hc, hcv⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec
        core.marker.CopyU8 «to» sl (by rw [hl, ← h4, hd]; simp at hsll; scalar_tac))
      refine ⟨c, hc, ?_⟩
      rw [hcv, hslv, ← h4]
      rfl

end QpackRefines
