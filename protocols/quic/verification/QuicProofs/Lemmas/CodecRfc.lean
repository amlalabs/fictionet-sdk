import QuicProofs.Lemmas.ReaderFacts

/-! # The QUIC codec against the QUIC RFC spec

The top theorems of the codec in `protocols/quic` (`src/quic.rs`,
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
    refine ⟨by rw [hr], by rw [hr], he, by rw [hr], ?_⟩
    have := decode_octs (window r)
    rw [hd] at this
    exact this
  | Ok v =>
    obtain ⟨⟨hb, he, ha, hae⟩, hd⟩ := hres
    have hdo := decode_octs (window r)
    rw [hd] at hdo
    simp only [Option.map_some] at hdo
    have hw' : window r' = (window r).drop v.width.val := window_adv ⟨hb, he, ha, hae⟩
    refine ⟨hb, he, ha, ?_, ?_⟩
    · obtain ⟨c, hc, henc⟩ := Wire.Varint.decode_encodes hdo
      have hsplit : octs (window r) = octs ((window r).take v.width.val) ++ octs (window r') := by
        rw [hw', ← List.map_append, List.take_append_drop]
      rw [hsplit] at hc
      have hc' := List.append_cancel_right hc
      have hlen := window_length r h
      have htake : (window r).take v.width.val = (r.bytes.val.drop r.at.val).take v.width.val := by
        simp only [window, List.take_take]
        congr 1
        omega
      rw [← htake, hc']
      exact henc
    · simp only [window, hb, he] at hdo
      exact hdo


theorem varint_new_rfc (x : U64) :
    quic.varint.VarInt.new x ⦃ res =>
      match res with
      | .Ok v => v.value = x ∧ v.width.val = QuicSpec.varintMinLen x.val
      | .Err e => e = .Size ∧ QuicSpec.varintMax < x.val ⦄ := by
  unfold quic.varint.VarInt.new quic.varint.varint_len
  have h0 : (0#u64 ≤ x) := by scalar_tac
  simp only [h0, ↓reduceIte]
  by_cases a1 : x.val ≤ 63
  · have : x ≤ 63#u64 := by scalar_tac
    simp [this, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, lift,
      QuicSpec.varintMinLen, Wire.Varint.minWidth, Wire.Varint.minTag]
    omega
  · have : ¬ x ≤ 63#u64 := by scalar_tac
    have h64 : 64#u64 ≤ x := by scalar_tac
    simp only [this, h64, ↓reduceIte]
    by_cases a2 : x.val ≤ 16383
    · have : x ≤ 16383#u64 := by scalar_tac
      simp [this, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, lift,
        QuicSpec.varintMinLen, Wire.Varint.minWidth, Wire.Varint.minTag]
      split_ifs <;> omega
    · have : ¬ x ≤ 16383#u64 := by scalar_tac
      have h2 : 16384#u64 ≤ x := by scalar_tac
      simp only [this, h2, ↓reduceIte]
      by_cases a3 : x.val ≤ 1073741823
      · have : x ≤ 1073741823#u64 := by scalar_tac
        simp [this, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, lift,
          QuicSpec.varintMinLen, Wire.Varint.minWidth, Wire.Varint.minTag]
        split_ifs <;> omega
      · have : ¬ x ≤ 1073741823#u64 := by scalar_tac
        have h3 : 1073741824#u64 ≤ x := by scalar_tac
        simp only [this, h3, ↓reduceIte]
        by_cases a4 : x.val ≤ 4611686018427387903
        · have : x ≤ 4611686018427387903#u64 := by scalar_tac
          simp [this, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, lift,
            QuicSpec.varintMinLen, Wire.Varint.minWidth, Wire.Varint.minTag]
          split_ifs <;> omega
        · have : ¬ x ≤ 4611686018427387903#u64 := by scalar_tac
          simp [this, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, QuicSpec.varintMax, Wire.Varint.max]
          omega

end QuicCodecRfc
