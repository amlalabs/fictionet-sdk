import QuicProofs.Effect.Integer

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

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic QuicReaderFacts QuicIntegerEffect

namespace QuicIntegerRfc

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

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
    simp only [List.foldlM, pure_tc_eq, spec_ok, Wire.Varint.resume, width_u8, List.length_nil]
    have h0 : 0 < 2 ^ (first.val / 64) - (stored.length + 1) := by have := hm.lt_width; omega
    simp only [h0, ↓reduceIte]
    exact hm.out_none
  | cons b l ih =>
    intro stored s hm
    apply fold_cons_spec
    apply spec_mono (byte_mid_spec s first stored b hm)
    rintro s1 ⟨hdone, hmid⟩
    by_cases hlast : stored.length + 2 = 2 ^ (first.val / 64)
    · obtain ⟨x, hd⟩ := hdone hlast
      rw [done_fold s1 hd.given_true l, spec_ok, resume_last first stored b l (by rw [width_u8]; exact hlast)]
      exists x
      refine ⟨hd.out_eq, hd.val_eq, hd.width_eq, ?_⟩
      rw [hd.width_eq, ← hlast]
      simp
      omega
    · have hlt2 : stored.length + 2 < 2 ^ (first.val / 64) := by have := hm.lt_width; omega
      rw [resume_cons first stored b l (by rw [width_u8]; exact hlt2)]
      apply spec_mono (ih (stored ++ [b]) s1 (hmid hlt2))
      intro s' hs'
      split at hs'
      · exact hs'
      · obtain ⟨x, hrest⟩ := hs'
        exists x
        refine ⟨hrest.1, hrest.2.1, hrest.2.2.1, ?_⟩
        rw [hrest.2.2.2]
        simp
        omega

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
    exact integer_empty_out
  | cons b l =>
    apply fold_cons_spec
    apply spec_mono (byte_first_spec b)
    rintro s1 ⟨hdone, hmid⟩
    simp only [Wire.Varint.Partial.feed]
    by_cases h1 : 2 ^ (b.val / 64) = 1
    · obtain ⟨x, hd⟩ := hdone h1
      rw [done_fold s1 hd.given_true l, spec_ok]
      have hr : Wire.Varint.resume b [] l = .value (b.val % 64) l := by
        unfold Wire.Varint.resume
        rw [width_u8, h1]
        simp only [List.length_nil, Nat.sub_self, Nat.not_lt_zero, ↓reduceIte, List.take_zero,
          List.drop_zero, List.append_nil, value_u8, Wire.beNat_cons, List.length_nil, pow_zero,
          Nat.mul_one, Wire.beNat]
        simp
      rw [hr]
      refine ⟨x, hd.out_eq, hd.val_eq, ?_⟩
      rw [hd.width_eq]; simp; omega
    · have hlt : 1 < 2 ^ (b.val / 64) := by
        have := Nat.one_le_two_pow (n := b.val / 64); omega
      apply spec_mono (mid_fold b l [] s1 (hmid hlt))
      intro s' hs'
      split at hs'
      · exact hs'
      · obtain ⟨x, hrest⟩ := hs'
        refine ⟨x, hrest.1, hrest.2.1, ?_⟩
        rw [hrest.2.2.2]
        simp
        omega

end QuicIntegerRfc
