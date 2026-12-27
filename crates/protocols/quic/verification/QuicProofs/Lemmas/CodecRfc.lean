import QuicProofs.Effect.CodecRfc

/-! # The QUIC codec against the QUIC RFC spec

The top theorems of the codec in `crates/protocols/quic` (`src/quic.rs`,
`src/quic/wire.rs`), each stated as the translated Rust
(`FictionetProtoQuic`) meeting the QUIC RFC spec (`rfc/quic`:
`QuicProtoSpec`, and the shared integer of `WireVarint`) directly. A
translated octet is the spec octet with the same bits (`octs` below, a
notation that leaves no constant behind). A reader's part is the octets of
`r.bytes` from `r.at` to `r.end`.

* `varint_read_rfc`: `Reader::varint` reads exactly the spec's
  `Wire.Varint.decode` of the part (RFC 9000 section 16): the same value,
  the same octets left, and the same refusal when the part ends inside the
  integer. The octets it passes are a `VarintEnc` encoding of the value.
* `varint_new_rfc`: `VarInt::new` gives a value the shortest width that
  holds it (`varintMinLen`, Table 4), and refuses exactly the values above
  `varintMax`. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic QuicReaderFacts

namespace QuicCodecRfc


set_option quotPrecheck false in
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

theorem decode_cons' {α : Type} [Wire.Octet α] (l : List α) (b : α) (tl : List α)
    (h : l = b :: tl) :
    Wire.Varint.decode l = if l.length < Wire.Varint.width b then none
      else some (Wire.Varint.value (l.take (Wire.Varint.width b)) %
        2 ^ (8 * Wire.Varint.width b - 2), l.drop (Wire.Varint.width b)) := by
  subst h; rfl

theorem decode_octs (l : List U8) :
    Wire.Varint.decode (octs l) = (Wire.Varint.decode l).map (fun p => (p.1, octs p.2)) := by
  cases l with
  | nil => rfl
  | cons b t =>
    rw [decode_cons' (octs (b :: t)) (⟨b.bv⟩ : UInt8) (octs t) rfl, decode_cons' (b :: t) b t rfl,
      List.length_map, width_oct, ← List.map_take, ← List.map_drop, value_octs]
    split <;> rfl

theorem varint_read_rfc (r : quic.wire.Reader) (h1 : r.at.val ≤ r.end.val)
    (h2 : r.end.val ≤ r.bytes.length) :
    quic.wire.Reader.varint r ⦃ res r' =>
      r'.bytes = r.bytes ∧ r'.end = r.end ∧
      match res with
      | .Ok v =>
          r'.at.val = r.at.val + v.width.val ∧
          QuicSpec.VarintEnc v.value.val (octs ((r.bytes.val.drop r.at.val).take v.width.val)) ∧
          Wire.Varint.decode (octs ((r.bytes.val.drop r.at.val).take (r.end.val - r.at.val))) =
            some (v.value.val, octs ((r.bytes.val.drop r'.at.val).take (r.end.val - r'.at.val)))
      | .Err e => e = .Cut ∧ r'.at = r.at ∧
          Wire.Varint.decode (octs ((r.bytes.val.drop r.at.val).take (r.end.val - r.at.val))) =
            none ⦄ := by
  have h : Ok' r := ⟨h1, h2⟩
  apply spec_mono (varint_spec r h)
  rintro ⟨res, r'⟩ hres
  cases res with
  | Err e =>
    obtain ⟨he, hd, hr⟩ := hres
    refine ⟨by rw [hr], by rw [hr], ?_⟩
    refine ⟨he, by rw [hr], ?_⟩
    have := decode_octs (window r)
    rw [hd] at this
    exact this
  | Ok v =>
    obtain ⟨hadv, hd⟩ := hres
    have hdo := decode_octs (window r)
    rw [hd] at hdo
    simp only [Option.map_some] at hdo
    have hw' : window r' = (window r).drop v.width.val := window_adv hadv
    refine ⟨hadv.bytes, hadv.end_eq, ?_⟩
    refine ⟨hadv.at_eq, ?_, ?_⟩
    · obtain ⟨c, hc, henc⟩ := Wire.Varint.decode_encodes hdo
      have hsplit : octs (window r) = octs ((window r).take v.width.val) ++ octs (window r') := by
        rw [hw', ← List.map_append, List.take_append_drop]
      rw [hsplit] at hc
      have hc' := List.append_cancel_right hc
      have hlen := window_length r h
      have htake : (window r).take v.width.val = (r.bytes.val.drop r.at.val).take v.width.val := by
        simp only [window, List.take_take]
        congr 1
        have := hadv.at_le
        have := hadv.at_eq
        omega
      rw [← htake, hc']
      exact henc
    · simp only [window, hadv.bytes, hadv.end_eq] at hdo
      exact hdo


theorem varint_new_rfc (x : U64) :
    quic.varint.VarInt.new x ⦃ res =>
      match res with
      | .Ok v => v.value = x ∧ v.width.val = QuicSpec.varintMinLen x.val
      | .Err e => e = .Size ∧ QuicSpec.varintMax < x.val ⦄ :=
  QuicCodecEffect.varint_new_spec x

end QuicCodecRfc
