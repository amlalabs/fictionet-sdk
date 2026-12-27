import QuicProofs.Effect.ReaderFacts

/-! # Effect lemmas for `VarInt::new` and `varint_len` -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic QuicReaderFacts

namespace QuicCodecEffect

theorem varint_new_spec (x : U64) :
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

end QuicCodecEffect
