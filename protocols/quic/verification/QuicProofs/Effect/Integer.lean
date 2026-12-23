import QuicProofs.Effect.ReaderFacts

/-! # The incremental integer reader: effect lemmas -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic QuicReaderFacts

namespace QuicIntegerEffect


/-- The reader's `byte`. -/
abbrev B := quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte

/-- A reader part-way through an integer whose first octet was `first` and
whose later octets so far are `stored`. -/
structure Mid (s : quic.varint.Integer) (first : U8) (stored : List U8) : Prop where
  have_eq : s.have.val = stored.length + 1
  width_eq : s.width.val = 2 ^ (first.val / 64)
  lt_width : stored.length + 1 < 2 ^ (first.val / 64)
  given_false : s.given = false
  out_none : s.out = none
  val_eq : s.value.val = (first.val % 64) * 256 ^ stored.length + Wire.beNat stored

/-- Output state when feeding a byte completes an integer. -/
structure ByteDone (s1 : quic.varint.Integer) (v w : Nat) (x : quic.varint.VarInt) : Prop where
  given_true : s1.given = true
  out_eq : s1.out = some (.Ok (.Last x))
  val_eq : x.value.val = v
  width_eq : x.width.val = w

theorem integer_empty_have : quic.varint.Integer.EMPTY.have.val = 0 := by
  simp [quic.varint.Integer.EMPTY]

theorem integer_empty_given : quic.varint.Integer.EMPTY.given = false := by
  simp [quic.varint.Integer.EMPTY]

theorem integer_empty_out : quic.varint.Integer.EMPTY.out = none := by
  simp [quic.varint.Integer.EMPTY]

/-- A reader that has given its integer keeps it. -/
theorem done_fold (s : quic.varint.Integer) (hg : s.given = true) :
    ∀ l : List U8, List.foldlM B s l = ok s
  | [] => rfl
  | b :: l => by
    have ih := done_fold s hg l
    rw [List.foldlM_cons]
    have hb : B s b = ok s := by
      simp [B, quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte,
        quic.varint.Integer.Insts.Fictionet_codecParseBytewise.full, hg]
    rw [hb, bind_tc_ok]
    exact ih

/-- One octet after the first: the integer completes, or the reader moves on. -/
theorem byte_mid_spec (s : quic.varint.Integer) (first : U8) (stored : List U8) (b : U8)
    (hm : Mid s first stored) :
    B s b ⦃ s1 =>
      (stored.length + 2 = 2 ^ (first.val / 64) →
        ∃ x : quic.varint.VarInt, ByteDone s1
          ((first.val % 64) * 256 ^ (stored.length + 1) + Wire.beNat (stored ++ [b]))
          (2 ^ (first.val / 64)) x) ∧
      (stored.length + 2 < 2 ^ (first.val / 64) → Mid s1 first (stored ++ [b])) ⦄ := by
  have hh := hm.have_eq
  have hw := hm.width_eq
  have hlt := hm.lt_width
  have hg := hm.given_false
  have ho := hm.out_none
  have hv := hm.val_eq
  have hW : 2 ^ (first.val / 64) ≤ 8 := by
    have := width_lt first
    have : 2 ^ (first.val / 64) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have hb256 : b.val < 256 := by have := b.hBounds; simpa using this
  have hf : first.val % 64 < 64 := Nat.mod_lt _ (by decide)
  have hbn : Wire.beNat stored < 256 ^ stored.length := Wire.beNat_lt stored
  have hvbound : s.value.val * 256 < 2 ^ 64 := by
    rw [hv]
    have hpow : 256 ^ stored.length ≤ 256 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
    have : (first.val % 64) * 256 ^ stored.length + Wire.beNat stored < 64 * 256 ^ stored.length := by
      have := Nat.mul_le_mul_right (256 ^ stored.length) (show first.val % 64 + 1 ≤ 64 by omega)
      nlinarith
    have : 64 * 256 ^ stored.length ≤ 64 * 256 ^ 6 := Nat.mul_le_mul_left _ hpow
    have h64 : (64 * 256 ^ 6 : Nat) * 256 ≤ 2 ^ 64 := by norm_num
    nlinarith
  unfold B quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte
    quic.varint.Integer.Insts.Fictionet_codecParseBytewise.full quic.varint.Integer.take
  have hh0 : ¬ s.have = 0#u8 := by intro e; have := congrArg UScalar.val e; simp at this; omega
  simp only [hg, ho, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte, bind_ok, hh0]
  step as ⟨i2, hi2, _⟩
  simp only [lift, bind_ok]
  have hi2' : i2.val = s.value.val * 256 := by
    rw [hi2]
    simp only [Nat.shiftLeft_eq, U64.size]
    have h64 : (2:Nat) ^ U64.numBits = 2 ^ 64 := by simp [U64.numBits]
    rw [h64, show (2:Nat) ^ 8 = 256 by norm_num, Nat.mod_eq_of_lt hvbound]
  have hv1 : (i2 ||| core.convert.num.FromU64U8.from b).val = s.value.val * 256 + b.val := by
    rw [UScalar.val_or, hi2', core.convert.num.FromU64U8.from_val_eq]
    have := or_byte s.value.val b.val hb256
    rw [Nat.shiftLeft_eq] at this
    simpa using this
  have hsat : (core.num.U8.saturating_add s.have 1#u8).val = stored.length + 2 := by
    rw [core.num.U8.saturating_add_val_eq, hh]
    simp only [UScalar.max_UScalarTy_U8_eq]
    have : U8.max = 255 := by simp [U8.max, U8.numBits]
    rw [this]
    simp
    omega
  have hval : s.value.val * 256 + b.val =
      (first.val % 64) * 256 ^ (stored.length + 1) + Wire.beNat (stored ++ [b]) := by
    rw [hv, Wire.beNat_append_byte, Nat.pow_succ]
    ring
  by_cases hlast : stored.length + 2 = 2 ^ (first.val / 64)
  · have heq : core.num.U8.saturating_add s.have 1#u8 = s.width :=
      UScalar.eq_of_val_eq (by rw [hsat, hw, hlast])
    simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok, Std.uncurry, spec_ok]
    exact ⟨fun _ => ⟨_, ByteDone.mk rfl rfl (by rw [hv1, hval]) hw⟩, fun h => absurd h (by omega)⟩
  · have hne : (core.num.U8.saturating_add s.have 1#u8 != s.width) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro e
      have := congrArg UScalar.val e
      rw [hsat, hw] at this
      exact hlast this
    simp only [hne, ↓reduceIte, bind_ok, Std.uncurry, spec_ok]
    refine ⟨fun h => absurd h hlast, fun hlt2 => Mid.mk ?_ hw ?_ rfl rfl ?_⟩
    · rw [hsat]; simp
    · simp; omega
    · rw [hv1, hval]; simp

/-- The first octet on any fresh reader: its two high bits say the width. -/
theorem byte_fresh_spec (s : quic.varint.Integer) (hh : s.have.val = 0)
    (hg : s.given = false) (ho : s.out = none) (b : U8) :
    B s b ⦃ s1 =>
      (2 ^ (b.val / 64) = 1 →
        ∃ x : quic.varint.VarInt, ByteDone s1 (b.val % 64) 1 x) ∧
      (1 < 2 ^ (b.val / 64) → Mid s1 b []) ⦄ := by
  have hh0 : s.have = 0#u8 := UScalar.eq_of_val_eq hh
  unfold B quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte
    quic.varint.Integer.Insts.Fictionet_codecParseBytewise.full quic.varint.Integer.take
  simp only [hh0, hg, ho, Bool.false_eq_true, Option.isSome_none, core.option.Option.is_some,
    ↓reduceIte, bind_ok]
  step as ⟨i2, hi2, _⟩
  have hi2' : i2.val = b.val / 64 := by rw [hi2, Nat.shiftRight_eq_div_pow]
  have h4 := width_lt b
  step as ⟨i3, hi3, _⟩
  have hi3' : i3.val = 2 ^ (b.val / 64) := by
    rw [hi3, Nat.shiftLeft_eq, hi2', Nat.one_mul]
    apply Nat.mod_eq_of_lt
    have : 2 ^ (b.val / 64) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    simp [U8.size, U8.numBits]
    omega
  simp only [lift, bind_ok]
  have hsat : (core.num.U8.saturating_add 0#u8 1#u8).val = 1 := by
    rw [core.num.U8.saturating_add_val_eq]; simp [U8.max, U8.numBits]
  have hmask : (core.convert.num.FromU64U8.from (b &&& 63#u8)).val = b.val % 64 := by
    rw [core.convert.num.FromU64U8.from_val_eq, UScalar.val_and]
    have : (63#u8).val = 2 ^ 6 - 1 := by simp
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  by_cases h1 : 2 ^ (b.val / 64) = 1
  · have heq : core.num.U8.saturating_add 0#u8 1#u8 = i3 :=
      UScalar.eq_of_val_eq (by rw [hsat, hi3', h1])
    simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok, Std.uncurry, spec_ok]
    exact ⟨fun _ => ⟨_, ByteDone.mk rfl rfl hmask (by rw [hi3', h1])⟩, fun h => absurd h (by omega)⟩
  · have hne : (core.num.U8.saturating_add 0#u8 1#u8 != i3) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro e
      have := congrArg UScalar.val e
      rw [hsat, hi3'] at this
      exact h1 this.symm
    simp only [hne, ↓reduceIte, bind_ok, Std.uncurry, spec_ok]
    refine ⟨fun h => absurd h h1, fun hlt => Mid.mk ?_ hi3' ?_ rfl rfl ?_⟩
    · rw [hsat]; simp
    · simpa using hlt
    · rw [hmask]; simp [Wire.beNat]

/-- The first octet: its two high bits say the width. -/
theorem byte_first_spec (b : U8) :
    B quic.varint.Integer.EMPTY b ⦃ s1 =>
      (2 ^ (b.val / 64) = 1 →
        ∃ x : quic.varint.VarInt, ByteDone s1 (b.val % 64) 1 x) ∧
      (1 < 2 ^ (b.val / 64) → Mid s1 b []) ⦄ :=
  byte_fresh_spec quic.varint.Integer.EMPTY integer_empty_have integer_empty_given
    integer_empty_out b

end QuicIntegerEffect
