import QuicProofs.Lemmas.WriterFacts

/-! # The QUIC integer writer against the QUIC RFC spec

`Writer::varint` (`src/quic/wire.rs`) stated against the QUIC RFC spec
(`rfc/quic`, `QuicProtoSpec`, and the shared integer of `WireVarint`)
directly. A translated octet is the spec octet with the same bits
(`octs`, a notation that leaves no constant behind).

* `varint_write_rfc`: `Writer::varint` writes, at the writer's position and
  nowhere else, an encoding of the value in the width the integer carries
  (`QuicSpec.VarintEnc`, RFC 9000 section 16). It refuses exactly the
  integers whose width has no encoding of their value, and those that do
  not fit the room left. When the width is the shortest
  (`QuicSpec.varintMinLen`, which `VarInt::new` gives: `varint_new_rfc`),
  the octets are the shortest encoding (`QuicSpec.VarintMinEnc`), the
  spec writer's `Wire.Varint.write`. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic

namespace QuicWriterRfc

set_option quotPrecheck false in
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

theorem value_beBytes (n x : Nat) (h : x < 256 ^ n) :
    Wire.Varint.value (octs (Wire.beBytes n x)) = x := by
  rw [QuicReaderFacts.value_octs, QuicReaderFacts.value_u8, Wire.beNat_beBytes,
    Nat.mod_eq_of_lt h]

theorem tag_lt (k : Fin 4) (v : Nat) (hv : v < 2 ^ (8 * 2 ^ k.val - 2)) :
    k.val * 2 ^ (8 * 2 ^ k.val - 2) + v < 256 ^ (2 ^ k.val) := by
  fin_cases k <;> simp at hv ⊢ <;> omega

/-- RFC 9000 section 16: `Writer::varint` writes an encoding of the value
in the integer's width, at the writer's position, refuses exactly the
widths without one and the integers the room cannot hold, and writes the
shortest encoding, the spec's `Wire.Varint.write`, for the shortest width. -/
theorem varint_write_rfc (w : quic.wire.Writer) (v : quic.varint.VarInt)
    (hw : w.at.val ≤ w.out.length) :
    quic.wire.Writer.varint w v ⦃ res w' _ =>
      match res with
      | .Ok _ => w'.at.val = w.at.val + v.width.val ∧ w'.out.val.length = w.out.val.length ∧
          w'.out.val.take w.at.val = w.out.val.take w.at.val ∧
          w'.out.val.drop w'.at.val = w.out.val.drop w'.at.val ∧
          QuicSpec.VarintEnc v.value.val (octs ((w'.out.val.drop w.at.val).take v.width.val)) ∧
          (v.width.val = QuicSpec.varintMinLen v.value.val →
            QuicSpec.VarintMinEnc v.value.val (octs ((w'.out.val.drop w.at.val).take v.width.val)) ∧
            octs ((w'.out.val.drop w.at.val).take v.width.val) = Wire.Varint.write v.value.val)
      | .Err e => e = .Shape .Size ∧ w' = w ∧
          ((¬ ∃ bs : QuicSpec.Bytes, bs.length = v.width.val ∧ QuicSpec.VarintEnc v.value.val bs) ∨
            w.out.length - w.at.val < v.width.val) ⦄ := by
  apply spec_mono (QuicWriterFacts.writer_varint_spec w v hw)
  rintro ⟨res, w', back⟩ hres
  cases res with
  | Err e =>
    obtain ⟨he, hw', hor⟩ := hres
    refine ⟨he, hw', ?_⟩
    rcases hor with hno | hroom
    · left
      intro h
      obtain ⟨bs, hl, k, hrest⟩ := h
      exact hno ⟨k, by rw [← hl, hrest.1], hrest.2.1⟩
    · exact Or.inr hroom
  | Ok u =>
    obtain ⟨k, hvw⟩ := hres
    have hlen := QuicWriterFacts.beBytes_length v.width.val
      (k.val * 2 ^ (8 * 2 ^ k.val - 2) + v.value.val)
    have hfit : w.at.val + (Wire.beBytes v.width.val
        (k.val * 2 ^ (8 * 2 ^ k.val - 2) + v.value.val)).length ≤ w.out.val.length := by
      rw [hlen]; have := hvw.room; simp only [Slice.length] at this hw; omega
    have hat : w.at.val ≤ w.out.val.length := by simp only [Slice.length] at hw; exact hw
    have hwritten : (w'.out.val.drop w.at.val).take v.width.val =
        Wire.beBytes v.width.val (k.val * 2 ^ (8 * 2 ^ k.val - 2) + v.value.val) := by
      have := QuicWriterFacts.put_written w.out.val w.at.val
        (Wire.beBytes v.width.val (k.val * 2 ^ (8 * 2 ^ k.val - 2) + v.value.val)) hat
      rw [hlen] at this
      rw [hvw.out_eq]
      exact this
    have henc : QuicSpec.VarintEnc v.value.val
        (octs ((w'.out.val.drop w.at.val).take v.width.val)) := by
      rw [hwritten]
      refine ⟨k, by rw [List.length_map, hlen, hvw.width_eq], hvw.val_lt, ?_⟩
      rw [value_beBytes _ _ (by rw [hvw.width_eq]; exact tag_lt k _ hvw.val_lt)]
    refine ⟨hvw.at_eq, by rw [hvw.out_eq, QuicWriterFacts.put_length _ _ _ hfit], ?_⟩
    refine ⟨by rw [hvw.out_eq, QuicWriterFacts.put_prefix _ _ _ hat], ?_, ?_⟩
    · have := QuicWriterFacts.put_suffix w.out.val w.at.val
        (Wire.beBytes v.width.val (k.val * 2 ^ (8 * 2 ^ k.val - 2) + v.value.val)) hat
      rw [hlen] at this
      rw [hvw.out_eq, hvw.at_eq]
      exact this
    · refine ⟨henc, ?_⟩
      intro hmin
      have hlenw : (octs ((w'.out.val.drop w.at.val).take v.width.val)).length =
          QuicSpec.varintMinLen v.value.val := by
        rw [hwritten, List.length_map, hlen, hmin]
      refine ⟨⟨henc, hlenw⟩, ?_⟩
      have hkm : k.val = Wire.Varint.minTag v.value.val := by
        have : 2 ^ k.val = 2 ^ Wire.Varint.minTag v.value.val := by
          rw [← hvw.width_eq, hmin]; rfl
        exact Nat.pow_right_injective (le_refl 2) this
      rw [hwritten, Wire.Varint.write, ← hkm, ← hvw.width_eq]
      rfl

end QuicWriterRfc
