import QuicProofs.Lemmas.ReaderFacts

/-! # The incremental integer reader against the shared integer spec

`Integer`, the octet-at-a-time reader of `src/quic.rs` (its `Bytewise::byte`),
against the incremental reader of `WireVarint` (`Wire.Varint.Partial`, RFC
9000 section 16), stated over the prelude's octets (`Wire.Byte`, the
translation's `U8`), which that spec is written for.

* `integer_feed_rfc`: feeding octets one at a time to an empty `Integer`
  gives the integer exactly when the spec's reader, given the same octets
  at once, completes one (`Wire.Varint.Partial.feed`): the same value, in
  the width its first octet says. Until then nothing is given; octets
  after the integer are not read. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic QuicReaderFacts

namespace QuicIntegerRfc

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

/-- The reader's `byte`. -/
abbrev B := quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte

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

/-- A reader part-way through an integer whose first octet was `first` and
whose later octets so far are `stored`. -/
def Mid (s : quic.varint.Integer) (first : U8) (stored : List U8) : Prop :=
  s.have.val = stored.length + 1 ∧ s.width.val = 2 ^ (first.val / 64) ∧
    stored.length + 1 < 2 ^ (first.val / 64) ∧ s.given = false ∧ s.out = none ∧
    s.value.val = (first.val % 64) * 256 ^ stored.length + Wire.beNat stored

/-- The masked value of a complete integer. -/
theorem mask_eq (a P r : Nat) (hr : r < P) : (a * P + r) % (64 * P) = (a % 64) * P + r := by
  have e : a * P + r = (a % 64 * P + r) + 64 * P * (a / 64) := by
    have h := Nat.div_add_mod a 64
    calc a * P + r = (64 * (a / 64) + a % 64) * P + r := by rw [h]
      _ = _ := by ring
  have : a % 64 < 64 := Nat.mod_lt _ (by decide)
  have bound : a % 64 * P + r < 64 * P := by
    calc a % 64 * P + r < a % 64 * P + P := by omega
      _ = (a % 64 + 1) * P := by ring
      _ ≤ 64 * P := Nat.mul_le_mul_right _ (by omega)
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bound]

/-- One more octet before the end of the integer moves it into `stored`. -/
theorem resume_cons (first : U8) (stored : List U8) (b : U8) (l : List U8)
    (h : stored.length + 2 < Wire.Varint.width first) :
    Wire.Varint.resume first stored (b :: l) = Wire.Varint.resume first (stored ++ [b]) l := by
  unfold Wire.Varint.resume
  simp only [List.length_cons, List.length_append, List.length_singleton, List.length_nil]
  have hn : Wire.Varint.width first - (stored.length + 1) =
      (Wire.Varint.width first - (stored.length + 1 + 1)) + 1 := by omega
  split_ifs with h1 h2 h2
  · simp [List.append_assoc]
  · omega
  · omega
  · rw [hn, List.take_succ_cons, List.drop_succ_cons]
    simp [List.append_assoc]

theorem fold_cons_spec {f : quic.varint.Integer → U8 → Result quic.varint.Integer}
    {s : quic.varint.Integer} {b : U8} {l : List U8} {Q : quic.varint.Integer → Prop}
    (h : f s b ⦃ s1 => List.foldlM f s1 l ⦃ Q ⦄ ⦄) : List.foldlM f s (b :: l) ⦃ Q ⦄ := by
  rw [List.foldlM_cons, bind_tc_eq]
  exact spec_bind h (fun _ hx => hx)

/-- One octet after the first: the integer completes, or the reader moves on. -/
theorem byte_mid_spec (s : quic.varint.Integer) (first : U8) (stored : List U8) (b : U8)
    (hm : Mid s first stored) :
    B s b ⦃ s1 =>
      (stored.length + 2 = 2 ^ (first.val / 64) → s1.given = true ∧
        ∃ x : quic.varint.VarInt, s1.out = some (.Ok (.Last x)) ∧
          x.value.val = (first.val % 64) * 256 ^ (stored.length + 1) +
            Wire.beNat (stored ++ [b]) ∧ x.width.val = 2 ^ (first.val / 64)) ∧
      (stored.length + 2 < 2 ^ (first.val / 64) → Mid s1 first (stored ++ [b])) ⦄ := by
  obtain ⟨hh, hw, hlt, hg, ho, hv⟩ := hm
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
    refine ⟨fun _ => ⟨trivial, _, rfl, by rw [hv1, hval], by rw [hw]⟩, fun h => absurd h (by omega)⟩
  · have hne : (core.num.U8.saturating_add s.have 1#u8 != s.width) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro e
      have := congrArg UScalar.val e
      rw [hsat, hw] at this
      exact hlast this
    simp only [hne, ↓reduceIte, bind_ok, Std.uncurry, spec_ok]
    refine ⟨fun h => absurd h hlast, fun hlt2 => ⟨?_, hw, ?_, rfl, rfl, ?_⟩⟩
    · rw [hsat]; simp
    · simp; omega
    · rw [hv1, hval]; simp

theorem resume_last (first : U8) (stored : List U8) (b : U8) (l : List U8)
    (h : stored.length + 2 = Wire.Varint.width first) :
    Wire.Varint.resume first stored (b :: l) =
      .value ((first.val % 64) * 256 ^ (stored.length + 1) + Wire.beNat (stored ++ [b])) l := by
  unfold Wire.Varint.resume
  have hn : Wire.Varint.width first - (stored.length + 1) = 1 := by omega
  dsimp only
  rw [hn]
  simp only [List.length_cons, show ¬ (l.length + 1 < 1) by omega, ↓reduceIte, List.take_succ_cons,
    List.take_zero, List.drop_succ_cons, List.drop_zero, value_u8]
  congr 1
  rw [Wire.beNat_cons, List.length_append, List.length_singleton]
  have hw : Wire.Varint.width first = stored.length + 2 := h.symm
  rw [hw]
  have hp : 2 ^ (8 * (stored.length + 2) - 2) = 64 * 256 ^ (stored.length + 1) := by
    rw [show 8 * (stored.length + 2) - 2 = 6 + 8 * (stored.length + 1) by omega, pow_add,
      pow_mul]
    norm_num
  rw [hp]
  exact mask_eq _ _ _ (by have := Wire.beNat_lt (stored ++ [b]); simpa using this)

theorem mid_fold (first : U8) :
    ∀ (l stored : List U8) (s : quic.varint.Integer), Mid s first stored →
      List.foldlM B s l ⦃ s' =>
        match Wire.Varint.resume first stored l with
        | .more _ => s'.out = none
        | .value v rest => ∃ x : quic.varint.VarInt, s'.out = some (.Ok (.Last x)) ∧
            x.value.val = v ∧ x.width.val = 2 ^ (first.val / 64) ∧
            x.width.val + rest.length = stored.length + 1 + l.length ⦄ := by
  intro l
  induction l with
  | nil =>
    intro stored s hm
    obtain ⟨hh, hw, hlt, hg, ho, hv⟩ := hm
    simp only [List.foldlM, pure_tc_eq, spec_ok, Wire.Varint.resume, width_u8, List.length_nil]
    have h0 : 0 < 2 ^ (first.val / 64) - (stored.length + 1) := by omega
    simp only [h0, ↓reduceIte]
    exact ho
  | cons b l ih =>
    intro stored s hm
    obtain ⟨hh, hw, hlt, hg, ho, hv⟩ := hm
    apply fold_cons_spec
    apply spec_mono (byte_mid_spec s first stored b ⟨hh, hw, hlt, hg, ho, hv⟩)
    rintro s1 ⟨hdone, hmid⟩
    by_cases hlast : stored.length + 2 = 2 ^ (first.val / 64)
    · obtain ⟨hg1, x, hx, hxv, hxw⟩ := hdone hlast
      rw [done_fold s1 hg1 l, spec_ok, resume_last first stored b l (by rw [width_u8]; exact hlast)]
      refine ⟨x, hx, hxv, hxw, ?_⟩
      rw [hxw, ← hlast]
      simp
      omega
    · have hlt2 : stored.length + 2 < 2 ^ (first.val / 64) := by omega
      rw [resume_cons first stored b l (by rw [width_u8]; exact hlt2)]
      apply spec_mono (ih (stored ++ [b]) s1 (hmid hlt2))
      intro s' hs'
      split at hs'
      · exact hs'
      · obtain ⟨x, hx, hxv, hxw, hxl⟩ := hs'
        refine ⟨x, hx, hxv, hxw, ?_⟩
        rw [hxl]
        simp
        omega

/-- The first octet: its two high bits say the width. -/
theorem byte_first_spec (b : U8) :
    B quic.varint.Integer.EMPTY b ⦃ s1 =>
      (2 ^ (b.val / 64) = 1 → s1.given = true ∧
        ∃ x : quic.varint.VarInt, s1.out = some (.Ok (.Last x)) ∧ x.value.val = b.val % 64 ∧
          x.width.val = 1) ∧
      (1 < 2 ^ (b.val / 64) → Mid s1 b []) ⦄ := by
  unfold B quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte
    quic.varint.Integer.Insts.Fictionet_codecParseBytewise.full quic.varint.Integer.take
    quic.varint.Integer.EMPTY
  simp only [Bool.false_eq_true, Option.isSome_none, core.option.Option.is_some, ↓reduceIte,
    bind_ok]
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
    refine ⟨fun _ => ⟨trivial, _, rfl, hmask, by rw [hi3', h1]⟩, fun h => absurd h (by omega)⟩
  · have hne : (core.num.U8.saturating_add 0#u8 1#u8 != i3) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro e
      have := congrArg UScalar.val e
      rw [hsat, hi3'] at this
      exact h1 this.symm
    simp only [hne, ↓reduceIte, bind_ok, Std.uncurry, spec_ok]
    refine ⟨fun h => absurd h h1, fun hlt => ⟨?_, hi3', ?_, rfl, rfl, ?_⟩⟩
    · rw [hsat]; simp
    · simpa using hlt
    · rw [hmask]; simp [Wire.beNat]

/-- RFC 9000 section 16: `Integer`, fed the octets one at a time, gives the
integer exactly when `Wire.Varint.Partial.feed` of the same octets
completes one, with the same value, in the width that counts the octets it
took. -/
theorem integer_feed_rfc (l : List U8) :
    List.foldlM quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte
        quic.varint.Integer.EMPTY l ⦃ s =>
      match Wire.Varint.Partial.feed Wire.Varint.Partial.first l with
      | .more _ => s.out = none
      | .value v rest => ∃ x : quic.varint.VarInt, s.out = some (.Ok (.Last x)) ∧
          x.value.val = v ∧ x.width.val + rest.length = l.length ⦄ := by
  cases l with
  | nil =>
    simp only [List.foldlM, pure_tc_eq, spec_ok, Wire.Varint.Partial.feed]
    simp [quic.varint.Integer.EMPTY]
  | cons b l =>
    apply fold_cons_spec
    apply spec_mono (byte_first_spec b)
    rintro s1 ⟨hdone, hmid⟩
    simp only [Wire.Varint.Partial.feed]
    by_cases h1 : 2 ^ (b.val / 64) = 1
    · obtain ⟨hg1, x, hx, hxv, hxw⟩ := hdone h1
      rw [done_fold s1 hg1 l, spec_ok]
      have hr : Wire.Varint.resume b [] l = .value (b.val % 64) l := by
        unfold Wire.Varint.resume
        rw [width_u8, h1]
        simp only [List.length_nil, Nat.sub_self, Nat.not_lt_zero, ↓reduceIte, List.take_zero,
          List.drop_zero, List.append_nil, value_u8, Wire.beNat_cons, List.length_nil, pow_zero,
          Nat.mul_one, Wire.beNat]
        simp
      rw [hr]
      refine ⟨x, hx, hxv, ?_⟩
      rw [hxw]; simp; omega
    · have hlt : 1 < 2 ^ (b.val / 64) := by
        have := Nat.one_le_two_pow (n := b.val / 64); omega
      apply spec_mono (mid_fold b l [] s1 (hmid hlt))
      intro s' hs'
      split at hs'
      · exact hs'
      · obtain ⟨x, hx, hxv, -, hxl⟩ := hs'
        refine ⟨x, hx, hxv, ?_⟩
        rw [hxl]
        simp
        omega

end QuicIntegerRfc
