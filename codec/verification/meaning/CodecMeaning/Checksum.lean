module

public import CodecMeaning.Pull
public import Library

@[expose] public section

/-! # `checksum::Internet`: the Internet checksum of RFC 1071

`Internet` takes bytes one at a time (`byte`) or a run at a time (`run`), in
any cuts, and `value` gives the Internet checksum of every byte it took:
the 16-bit one's complement of the one's-complement sum of their big-endian
16-bit words, an odd last byte padded with a zero low byte
(`Wire.internetChecksum`).

The state holds the one's-complement sum of the whole words so far (`sum`,
every carry folded back in) and the high byte of a word still waiting for
its low byte (`odd`). `run` adds eight bytes at a time as one 64-bit word,
adding each carry out of 64 bits back in (2^64 is 1 more than a multiple of
2^16 - 1, so this sum folds as the 16-bit words' sum does), and folds the
carries back to 16 bits once at the end. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Library Wire

namespace CodecMeaning

/-! ## The helpers -/

theorem land_65535 (n : Nat) : n &&& 65535 = n % 65536 :=
  Nat.and_two_pow_sub_one_eq_mod n 16

/-- `fold_to_16`'s loop folds the carries back as RFC 1071 section 4.1 does. -/
theorem fold_to_16_loop_spec (x : U64) :
    checksum.fold_to_16_loop x ⦃ y => y.val = foldCarries x.val ⦄ := by
  induction hn : x.val using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [checksum.fold_to_16_loop]
    step*
    · have hk : (65535#u64 : U64).val = 65535 := by simp
      rw [y_post, i1_post, i_post, UScalar.val_and, hk, land_65535, Nat.shiftRight_eq_div_pow,
        ← hn]
      have hi : i.val ≠ 0 := by
        intro h0; simp_all
      rw [i_post, Nat.shiftRight_eq_div_pow] at hi
      conv_rhs => rw [foldCarries]
      have : ¬ x.val < 65536 := by omega
      simp [this]
    · have hi : i.val = 0 := by simp_all
      rw [i_post, Nat.shiftRight_eq_div_pow] at hi
      rw [← hn, foldCarries_of_lt (by omega)]

/-- `fold_to_16` gives the 16-bit sum with every carry folded back in. -/
theorem fold_to_16_spec (x : U64) :
    checksum.fold_to_16 x ⦃ y => y.val = foldCarries x.val ⦄ := by
  unfold checksum.fold_to_16
  step with fold_to_16_loop_spec
  rw [UScalar.cast_val_eq, sum1_post]
  exact Nat.mod_eq_of_lt (foldCarries_lt _)

/-- `add` is one's-complement addition: the sum with its carry added back. -/
theorem add_spec (a w : U16) :
    checksum.add a w ⦃ r => r.val = foldCarries (a.val + w.val) ⦄ := by
  unfold checksum.add
  step
  have hm : UScalar.max UScalarTy.U16 = 65535 := by scalar_tac
  have hs : U16.size = 65536 := by scalar_tac
  have ha : a.val < 65536 := by scalar_tac
  have hw : w.val < 65536 := by scalar_tac
  split_ifs at total_post with hc
  · obtain ⟨ht, rfl⟩ := total_post
    simp only [↓reduceIte]
    step*
    rw [foldCarries_eq]
    split <;> omega
  · obtain ⟨ht, rfl⟩ := total_post
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    rw [foldCarries_eq]
    split <;> omega

/-- A carry out of the low 64 bits weighs one too. -/
theorem foldCarries_carry64 (a x : Nat) :
    foldCarries (a + x * 18446744073709551616) = foldCarries (a + x) := by
  rw [show x * 18446744073709551616 = (x * 4294967296) * 4294967296 by ring,
    foldCarries_carry32, foldCarries_carry32]

/-- `add_wide` is one's-complement addition of 64-bit words: the sum with
its carry added back, which folds to what the plain sum folds to. -/
theorem add_wide_spec (a w : U64) :
    checksum.add_wide a w ⦃ r => foldCarries r.val = foldCarries (a.val + w.val) ⦄ := by
  unfold checksum.add_wide
  step
  have hm : UScalar.max UScalarTy.U64 = 18446744073709551615 := by scalar_tac
  have hs : U64.size = 18446744073709551616 := by scalar_tac
  split_ifs at total_post with hc
  · obtain ⟨ht, rfl⟩ := total_post
    simp only [↓reduceIte]
    step*
    rw [r_post, show a.val + w.val = (total.val + 1) + (1 : Nat) * 18446744073709551616 - 1 by
      omega]
    rw [show (total.val + 1) + (1 : Nat) * 18446744073709551616 - 1 =
      total.val + 1 * 18446744073709551616 by omega, foldCarries_carry64]
  · obtain ⟨ht, rfl⟩ := total_post
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    rw [ht]

/-! ## Numbers from bytes -/

/-- The number whose base-256 digits are the bit vectors, least significant
first. -/
def leBits : List (BitVec 8) → Nat
  | [] => 0
  | x :: l => x.toNat + 256 * leBits l

theorem fromLEBytes_toNat : ∀ (l : List (BitVec 8)),
    (BitVec.fromLEBytes l).toNat = leBits l
  | [] => by simp [BitVec.fromLEBytes, leBits]
  | x :: l => by
    have ih := fromLEBytes_toNat l
    have hlt := (BitVec.fromLEBytes l).isLt
    have hx := x.isLt
    simp only [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_setWidth,
      BitVec.toNat_shiftLeft, leBits, List.length_cons]
    have h1 : 2 ^ 8 ≤ 2 ^ (8 * (l.length + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h0 : 2 ^ (8 * l.length) ≤ 2 ^ (8 * (l.length + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (8 * (l.length + 1)) = 2 ^ (8 * l.length) * 2 ^ 8 := by
      rw [← pow_add]; ring_nf
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hx h1), Nat.mod_eq_of_lt (lt_of_lt_of_le hlt h0),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by rw [h2]; exact Nat.mul_lt_mul_of_pos_right hlt (by norm_num)),
      Nat.lor_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq, ih]
    ring

theorem leBits_map (l : List U8) : leBits (l.map U8.bv) = leNat l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, leBits, leNat, ih]; rfl

theorem fromBEBytes_toNat (l : List U8) :
    (BitVec.fromBEBytes (l.map U8.bv)).toNat = beNat l := by
  rw [BitVec.fromBEBytes, BitVec.toNat_cast, ← List.map_reverse, fromLEBytes_toNat, leBits_map,
    leNat_eq_beNat_reverse, List.reverse_reverse]

/-- A 16-bit number read big-endian from two bytes. -/
theorem u16_from_be_bytes (a : Array U8 2#usize) :
    (core.num.U16.from_be_bytes a).val = beNat a.val := by
  rw [← UScalar.bv_toNat]
  unfold core.num.U16.from_be_bytes
  dsimp only
  rw [BitVec.toNat_cast, fromBEBytes_toNat]

/-- A 32-bit number read big-endian from four bytes. -/
theorem u32_from_be_bytes (a : Array U8 4#usize) :
    (core.num.U32.from_be_bytes a).val = beNat a.val := by
  rw [← UScalar.bv_toNat]
  unfold core.num.U32.from_be_bytes
  dsimp only
  rw [BitVec.toNat_cast, fromBEBytes_toNat]

/-- A 64-bit number read big-endian from eight bytes. -/
theorem u64_from_be_bytes (a : Array U8 8#usize) :
    (core.num.U64.from_be_bytes a).val = beNat a.val := by
  rw [← UScalar.bv_toNat]
  unfold core.num.U64.from_be_bytes
  dsimp only
  rw [BitVec.toNat_cast, fromBEBytes_toNat]

/-- A 128-bit number read big-endian from sixteen bytes. -/
theorem u128_from_be_bytes (a : Array U8 16#usize) :
    (core.num.U128.from_be_bytes a).val = beNat a.val := by
  rw [← UScalar.bv_toNat]
  unfold core.num.U128.from_be_bytes
  dsimp only
  rw [BitVec.toNat_cast, fromBEBytes_toNat]

/-- A word's bytes are its four network-order digits. -/
theorem u32_to_be_bytes (x : U32) :
    (core.num.U32.to_be_bytes x).val = beBytes 4 x.val := by
  have number : beNat (core.num.U32.to_be_bytes x).val = x.val := by
    have digits := core.num.U32.to_be_bytes.step_spec x
    simp only [lift, WP.spec_ok] at digits
    have mapped : (x.bv.toBEBytes.map (@UScalar.mk .U8)).map U8.bv = x.bv.toBEBytes := by
      rw [List.map_map]
      exact List.map_id _
    rw [digits, ← fromBEBytes_toNat, mapped]
    rw [BitVec.fromBEBytes, BitVec.toNat_cast, BitVec.toBEBytes, List.reverse_reverse]
    rw [BitVec.fromLEBytes_toLEBytes (w := 32) (by decide)]
    rfl
  have bytes := beBytes_beNat (core.num.U32.to_be_bytes x).val
  have size : (core.num.U32.to_be_bytes x).val.length = 4 := by simp
  rw [size, number] at bytes
  exact bytes.symm

/-- An IPv6-sized number's bytes are its sixteen network-order digits. -/
theorem u128_to_be_bytes (x : U128) :
    (core.num.U128.to_be_bytes x).val = beBytes 16 x.val := by
  have number : beNat (core.num.U128.to_be_bytes x).val = x.val := by
    have digits := core.num.U128.to_be_bytes.step_spec x
    simp only [lift, WP.spec_ok] at digits
    have mapped : (x.bv.toBEBytes.map (@UScalar.mk .U8)).map U8.bv = x.bv.toBEBytes := by
      rw [List.map_map]
      exact List.map_id _
    rw [digits, ← fromBEBytes_toNat, mapped]
    rw [BitVec.fromBEBytes, BitVec.toNat_cast, BitVec.toBEBytes, List.reverse_reverse]
    rw [BitVec.fromLEBytes_toLEBytes (w := 128) (by decide)]
    rfl
  have bytes := beBytes_beNat (core.num.U128.to_be_bytes x).val
  have size : (core.num.U128.to_be_bytes x).val.length = 16 := by simp
  rw [size, number] at bytes
  exact bytes.symm

/-! ## The functions -/

/-- `new` starts with no words and no pending byte. -/
theorem new_spec : checksum.Internet.new = ok { sum := 0#u16, odd := none } := rfl

/-- What a state's `value` complements: the sum, with a pending high byte
added as a word whose low byte is zero. -/
def pendingSum (s : checksum.Internet) : Nat :=
  match s.odd with
  | none => s.sum.val
  | some h => foldCarries (s.sum.val + h.val * 256)

/-- `value` is the 16-bit complement of the sum with the pending byte padded. -/
theorem value_spec (s : checksum.Internet) :
    checksum.Internet.value s ⦃ v => v.val = 65535 - pendingSum s ⦄ := by
  unfold checksum.Internet.value pendingSum
  have hnot : ∀ x : U16, (~~~x).val = 65535 - x.val := by
    intro x
    show (~~~x.bv).toNat = _
    rw [BitVec.toNat_not]; rfl
  cases s.odd with
  | none => simp only [WP.spec_ok, hnot]
  | some h =>
    simp only [lift, bind_ok]
    step
    step with add_spec
    have hh : h.val < 256 := by scalar_tac
    have hs : U16.size = 65536 := by scalar_tac
    rw [hnot, i2_post, i1_post, core.convert.num.FromU16U8.from_val_eq, Nat.shiftLeft_eq, hs,
      Nat.mod_eq_of_lt (by omega)]

/-- `span_at` gives the `count` bytes from `i`, when there are that many. -/
theorem span_at_spec (bytes : Slice U8) (i count : Usize) :
    checksum.span_at bytes i count ⦃ o => match o with
      | none => bytes.val.length < i.val + count.val
      | some p => i.val + count.val ≤ bytes.val.length ∧
          p.val = (bytes.val.drop i.val).take count.val ⦄ := by
  unfold checksum.span_at
  have hlen : bytes.val.length ≤ Usize.max := by scalar_tac
  step
  rcases o with _ | e
  · simp only [WP.spec_ok] at o_post ⊢
    scalar_tac
  · simp only at o_post ⊢
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
    by_cases hr : i.val + count.val ≤ bytes.val.length
    · have hcond : i ≤ e ∧ e.val ≤ bytes.length := by scalar_tac
      have he : e.val - i.val = count.val := by omega
      simp only [hcond, and_self, ↓reduceIte, WP.spec_ok]
      exact ⟨hr, by simp [List.slice, he]⟩
    · have hcond : ¬ (i ≤ e ∧ e.val ≤ bytes.length) := by scalar_tac
      simp only [hcond, ↓reduceIte, WP.spec_ok]
      omega

/-- `byte_in` gives the byte at `i` of a span that long. -/
theorem byte_in_spec (span : Slice U8) (i : Usize) (h : i.val < span.val.length) :
    checksum.byte_in span i = ok span.val[i.val] := by
  unfold checksum.byte_in
  rw [get_usize, List.getElem?_eq_getElem h]
  simp only [bind_ok]

/-- `wide_word` reads eight bytes as one big-endian 64-bit number. -/
theorem wide_word_spec (word : Slice U8) (h : word.val.length = 8) :
    checksum.wide_word word ⦃ x => x.val = beNat word.val ⦄ := by
  unfold checksum.wide_word
  have hk : ∀ k : Nat, k < 8 → ∀ hk : k < word.val.length,
      checksum.byte_in word (UScalar.ofNat k (by scalar_tac)) = ok word.val[k] := by
    intro k hk8 hk
    exact byte_in_spec word _ (by simp; omega)
  simp only [hk 0 (by omega) (by omega), hk 1 (by omega) (by omega), hk 2 (by omega) (by omega),
    hk 3 (by omega) (by omega), hk 4 (by omega) (by omega), hk 5 (by omega) (by omega),
    hk 6 (by omega) (by omega), hk 7 (by omega) (by omega), bind_ok, WP.spec_ok]
  rw [u64_from_be_bytes]
  congr 1
  apply List.ext_getElem (by simp [Array.make, h])
  intro n h1 h2
  simp only [Array.make] at h1 ⊢
  match n, h1 with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

/-- Eight bytes read as one big-endian 64-bit number add to a sum as their
four 16-bit words do. -/
theorem foldCarries_beNat_eight (a : Nat) (l : Bytes) (h : l.length = 8) :
    foldCarries (a + beNat l) = foldCarries (a + (words16 l).sum) := by
  match l, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    simp only [beNat, List.foldl_cons, List.foldl_nil, words16, List.sum_cons, List.sum_nil]
    rw [show a + ((((((((0 * 256 + b0.val) * 256 + b1.val) * 256 + b2.val) * 256 + b3.val) * 256 +
          b4.val) * 256 + b5.val) * 256 + b6.val) * 256 + b7.val) =
        (a + (b6.val * 256 + b7.val)) + ((b4.val * 256 + b5.val) +
          ((b2.val * 256 + b3.val) + (b0.val * 256 + b1.val) * 65536) * 65536) * 65536 by ring,
      foldCarries_carry,
      show a + (b6.val * 256 + b7.val) + ((b4.val * 256 + b5.val) +
          ((b2.val * 256 + b3.val) + (b0.val * 256 + b1.val) * 65536) * 65536) =
        (a + (b6.val * 256 + b7.val) + (b4.val * 256 + b5.val)) +
          ((b2.val * 256 + b3.val) + (b0.val * 256 + b1.val) * 65536) * 65536 by ring,
      foldCarries_carry,
      show a + (b6.val * 256 + b7.val) + (b4.val * 256 + b5.val) +
          ((b2.val * 256 + b3.val) + (b0.val * 256 + b1.val) * 65536) =
        (a + (b6.val * 256 + b7.val) + (b4.val * 256 + b5.val) + (b2.val * 256 + b3.val)) +
          (b0.val * 256 + b1.val) * 65536 by ring,
      foldCarries_carry]
    congr 1
    ring

/-! ## Eight bytes at a time -/

/-- `toChunksExact` cuts a list into whole chunks of `n` and a shorter rest. -/
theorem toChunksExact_parts {α : Type} (n : Nat) (hn : 0 < n) (l : List α) :
    (List.toChunksExact n hn l).1.flatten ++ (List.toChunksExact n hn l).2 = l ∧
      (∀ c ∈ (List.toChunksExact n hn l).1, c.length = n) ∧
      (List.toChunksExact n hn l).2.length < n := by
  induction hk : l.length using Nat.strong_induction_on generalizing l with
  | _ k ih =>
    unfold List.toChunksExact
    by_cases hl : l.length < n
    · simp [hl]
    · simp only [hl, ↓reduceDIte]
      obtain ⟨h1, h2, h3⟩ := ih (l.drop n).length (by simp; omega) (l.drop n) rfl
      refine ⟨?_, ?_, h3⟩
      · rw [List.flatten_cons, List.append_assoc, h1, List.take_append_drop]
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · simp; omega
        · exact h2 c hc

/-- `chunks_exact` with chunks of eight: whole chunks of eight bytes, then
fewer than eight left over, together the whole slice. -/
theorem chunks_exact_spec (s : Slice U8) :
    core.slice.Slice.chunks_exact s 8#usize ⦃ c =>
      (c.chunks.map Slice.val).flatten ++ c.remainder.val = s.val ∧
        (∀ x ∈ c.chunks, x.val.length = 8) ∧ c.remainder.val.length < 8 ⦄ := by
  unfold core.slice.Slice.chunks_exact
  have h8 : (8#usize : Usize).val = 8 := by simp
  have hpos : (8#usize : Usize).val > 0 := by simp
  simp only [hpos, ↓reduceDIte, WP.spec_ok, Slice.from_val]
  obtain ⟨h1, h2, h3⟩ := toChunksExact_parts (8#usize : Usize).val hpos s.val
  have hmap : ((List.toChunksExact (8#usize : Usize).val hpos s.val).1.attach.map
      (fun x => match x with
        | ⟨c, hc⟩ => Slice.from c (by
            have := List.toChunksExact_chunk_length hpos s.val c hc
            scalar_tac))).map Slice.val =
      (List.toChunksExact (8#usize : Usize).val hpos s.val).1 := by
    rw [List.map_map]
    conv_rhs => rw [← List.attach_map_subtype_val (List.toChunksExact _ hpos s.val).1]
    apply List.map_congr_left
    intro x _
    simp
  refine ⟨by rw [hmap, h1], ?_, lt_of_lt_of_eq h3 h8⟩
  intro x hx
  obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.mp hx
  simp only [Slice.from_val]
  rw [h2 c hc, h8]

/-- `run`'s word loop: it takes every chunk, leaves the remainder as it was,
and its sum folds as the sum it started with plus the 16-bit words of the
chunks. -/
theorem run_loop0_spec (chunks : List (Slice U8)) (rem : Slice U8) (acc : U64)
    (h : ∀ x ∈ chunks, x.val.length = 8) :
    checksum.Internet.Insts.Fictionet_codecParseBytewise.run_loop0
        { chunks := chunks, remainder := rem } acc ⦃ p =>
      p.1.remainder = rem ∧
        foldCarries p.2.val = foldCarries (acc.val + (words16 (chunks.map Slice.val).flatten).sum) ⦄ := by
  induction chunks generalizing acc with
  | nil =>
    rw [checksum.Internet.Insts.Fictionet_codecParseBytewise.run_loop0]
    simp [core.slice.iter.IteratorChunksExact.next, words16]
  | cons c cs ih =>
    rw [checksum.Internet.Insts.Fictionet_codecParseBytewise.run_loop0]
    simp only [core.slice.iter.IteratorChunksExact.next, bind_ok]
    have hc : c.val.length = 8 := h c (by simp)
    step with wide_word_spec c hc as ⟨w, hw⟩
    step with add_wide_spec as ⟨sum1, hsum1⟩
    apply WP.spec_mono (ih sum1 (fun x hx => h x (by simp [hx])))
    rintro ⟨words, total⟩ ⟨hr, ht⟩
    refine ⟨hr, ?_⟩
    rw [ht, ← foldCarries_add_left, hsum1, foldCarries_add_left, hw,
      show acc.val + beNat c.val + (words16 (cs.map Slice.val).flatten).sum =
        (acc.val + (words16 (cs.map Slice.val).flatten).sum) + beNat c.val by ring,
      foldCarries_beNat_eight _ _ hc, List.map_cons, List.flatten_cons,
      words16_sum_append _ _ (by rw [hc])]
    congr 1
    ring

/-- `byte` keeps a byte with nothing pending as the high byte of the next
word, and adds a word made with the pending high byte to the sum. -/
theorem byte_spec (s : checksum.Internet) (b : U8) :
    checksum.Internet.Insts.Fictionet_codecParseBytewise.byte s b ⦃ t =>
      match s.odd with
      | none => t = { s with odd := some b }
      | some h => t.odd = none ∧ t.sum.val = foldCarries (s.sum.val + (h.val * 256 + b.val)) ⦄ := by
  unfold checksum.Internet.Insts.Fictionet_codecParseBytewise.byte
  rcases s with ⟨sum, odd⟩
  cases odd with
  | none => simp [core.option.Option.take]
  | some h =>
    simp only [core.option.Option.take, lift, bind_ok]
    step with add_spec
    rw [t_post, u16_from_be_bytes]
    simp [Array.make, beNat]

/-! ## Byte at a time -/

/-- The translated `Bytewise` instance. -/
abbrev internetBytes := checksum.Internet.Insts.Fictionet_codecParseBytewise

/-- The state after one byte. -/
noncomputable abbrev ibyte : checksum.Internet → U8 → checksum.Internet := byteMeaning internetBytes

theorem byte_ok (s : checksum.Internet) (b : U8) :
    checksum.Internet.Insts.Fictionet_codecParseBytewise.byte s b = ok (ibyte s b) := by
  obtain ⟨t, ht, _⟩ := ok_of_spec (byte_spec s b)
  have he : ibyte s b = t := byteMeaning_of_eq _ _ _ _ ht
  rw [ht, he]

theorem ibyte_none (s : checksum.Internet) (b : U8) (h : s.odd = none) :
    ibyte s b = { s with odd := some b } := by
  obtain ⟨t, ht, hp⟩ := ok_of_spec (byte_spec s b)
  have he : ibyte s b = t := byteMeaning_of_eq _ _ _ _ ht
  rw [he]
  rw [h] at hp
  exact hp

theorem ibyte_some (s : checksum.Internet) (b h : U8) (hs : s.odd = some h) :
    (ibyte s b).odd = none ∧
      (ibyte s b).sum.val = foldCarries (s.sum.val + (h.val * 256 + b.val)) := by
  obtain ⟨t, ht, hp⟩ := ok_of_spec (byte_spec s b)
  have he : ibyte s b = t := byteMeaning_of_eq _ _ _ _ ht
  rw [he]
  rw [hs] at hp
  exact hp

theorem internet_ext {s t : checksum.Internet} (h1 : s.sum.val = t.sum.val) (h2 : s.odd = t.odd) :
    s = t := by
  rcases s with ⟨a, o⟩
  rcases t with ⟨b, p⟩
  simp only at h1 h2
  subst h2
  have : a = b := UScalar.eq_of_val_eq h1
  subst this
  rfl

/-- Whole words a byte at a time, from a state with nothing pending: the sum
grows by the words, and nothing is pending after. -/
theorem foldl_words : ∀ (l : List U8) (s : checksum.Internet), s.odd = none →
    l.length % 2 = 0 →
    (l.foldl ibyte s).odd = none ∧
      (l.foldl ibyte s).sum.val = foldCarries (s.sum.val + (words16 l).sum)
  | [], s, hs, _ => by
    have : s.sum.val < 65536 := by scalar_tac
    simp [hs, words16, foldCarries_of_lt this]
  | [_], _, _, h => by simp at h
  | a :: b :: l, s, hs, h => by
    have h1 := ibyte_none s a hs
    have h2 := ibyte_some (ibyte s a) b a (by rw [h1])
    rw [h1] at h2
    obtain ⟨ho, hv⟩ := foldl_words l (ibyte (ibyte s a) b) (by rw [h1]; exact h2.1)
      (by simp only [List.length_cons] at h; omega)
    simp only [List.foldl_cons]
    refine ⟨ho, ?_⟩
    rw [hv, h1, h2.2, foldCarries_add_left]
    simp only [words16, List.sum_cons]
    congr 1
    omega

/-! ## Run at a time -/

/-- `run`'s byte loop takes every byte from `i` with `byte`. -/
theorem run_loop1_spec (i : Usize) (s : checksum.Internet) (bytes : Slice U8) :
    checksum.Internet.Insts.Fictionet_codecParseBytewise.run_loop1 i s bytes ⦃ t =>
      t = (bytes.val.drop i.val).foldl ibyte s ⦄ := by
  induction hk : bytes.val.length - i.val using Nat.strong_induction_on generalizing i s with
  | _ k ih =>
    rw [checksum.Internet.Insts.Fictionet_codecParseBytewise.run_loop1, get_usize]
    by_cases hi : i.val < bytes.val.length
    · rw [List.getElem?_eq_getElem hi]
      have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
      have hsat : (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 := by
        have := usize_sat_add_val i 1#usize
        scalar_tac
      simp only [bind_ok, byte_ok, lift]
      apply WP.spec_mono (ih (bytes.val.length - (i.val + 1)) (by omega) _ (ibyte s _)
        (by rw [hsat]))
      intro t ht
      rw [ht, hsat, List.drop_eq_getElem_cons hi, List.foldl_cons]
    · simp only [List.getElem?_eq_none (by omega : bytes.val.length ≤ i.val), bind_ok, WP.spec_ok]
      rw [List.drop_eq_nil_of_le (by omega)]
      rfl

/-- What `run` does after pairing a pending byte: the bytes from `i` cut in
chunks of eight, the word loop over the chunks, the carries folded, then the
byte loop over the remainder. It takes every byte from `i` as `byte` would,
provided nothing is pending or no byte is left. -/
theorem run_rest (s1 : checksum.Internet) (bytes : Slice U8) (i : Usize)
    (hi : i.val ≤ bytes.val.length) (hs : s1.odd = none ∨ bytes.val.length ≤ i.val) :
    (do
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice U8) bytes { start := i }
      let words ← core.slice.Slice.chunks_exact s 8#usize
      let sum ← lift (core.convert.num.FromU64U16.from s1.sum)
      let (words1, sum1) ←
        checksum.Internet.Insts.Fictionet_codecParseBytewise.run_loop0 words sum
      let i2 ← checksum.fold_to_16 sum1
      let rest ← core.slice.iter.ChunksExact.getRemainder words1
      let self2 ←
        checksum.Internet.Insts.Fictionet_codecParseBytewise.run_loop1 0#usize
          { s1 with sum := i2 } rest
      let i1 := Slice.len bytes
      ok (i1, self2)) ⦃ p =>
        p.1.val = bytes.val.length ∧ p.2 = (bytes.val.drop i.val).foldl ibyte s1 ⦄ := by
  have hsum : (core.convert.num.FromU64U16.from s1.sum).val = s1.sum.val :=
    core.convert.num.FromU64U16.from_val_eq _
  have h16 : s1.sum.val < 65536 := by scalar_tac
  have hindex : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8) bytes { start := i } =
      ok (bytes.drop i) := by
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
    split
    · rfl
    · rename_i hn
      exact absurd (by simpa using hi) hn
  have hdrop : (bytes.drop i).val = bytes.val.drop i.val := by simp [Slice.drop]
  simp only [hindex, lift, bind_ok]
  obtain ⟨words, hwords, hflat, hlen8, hrem⟩ := ok_of_spec (chunks_exact_spec (bytes.drop i))
  rcases words with ⟨chunks, rem⟩
  simp only at hflat hlen8 hrem
  rw [hwords, bind_ok]
  step with run_loop0_spec chunks rem _ hlen8 as ⟨words1, sum1, hr, hfold⟩
  step with fold_to_16_spec as ⟨i2, i2_post⟩
  simp only [core.slice.iter.ChunksExact.getRemainder, bind_ok, hr]
  step with run_loop1_spec as ⟨self2, self2_post⟩
  refine ⟨by simp [Slice.len], ?_⟩
  rw [hsum] at hfold
  have hsplit : bytes.val.drop i.val = (chunks.map Slice.val).flatten ++ rem.val := by
    rw [← hdrop, hflat]
  have hmid : ((chunks.map Slice.val).flatten).foldl ibyte s1 = { s1 with sum := i2 } := by
    rcases hs with hs | hs
    · have hlen : ((chunks.map Slice.val).flatten).length % 2 = 0 := by
        rw [List.length_flatten, List.map_map]
        have hsum8 : ∀ l : List (Slice U8), (∀ x ∈ l, x.val.length = 8) →
            ((l.map (List.length ∘ Slice.val)).sum) % 2 = 0 := by
          intro l hl
          induction l with
          | nil => simp
          | cons x l ihl =>
            simp only [List.map_cons, List.sum_cons, Function.comp_apply]
            have hx := hl x (by simp)
            have := ihl (fun y hy => hl y (by simp [hy]))
            omega
        exact hsum8 chunks hlen8
      obtain ⟨ho, hv⟩ := foldl_words _ s1 hs hlen
      apply internet_ext
      · rw [hv, i2_post, hfold]
      · rw [ho, hs]
    · have hnil : bytes.val.drop i.val = [] := List.drop_eq_nil_of_le hs
      have hflat0 : (chunks.map Slice.val).flatten = [] := by
        rw [hsplit] at hnil
        exact (List.append_eq_nil_iff.mp hnil).1
      rw [hflat0] at hfold ⊢
      apply internet_ext
      · simp only [List.foldl_nil, words16, List.sum_nil, Nat.add_zero] at hfold ⊢
        rw [i2_post, hfold, foldCarries_of_lt h16]
      · rfl
  rw [self2_post, hsplit, List.foldl_append, hmid]
  simp

/-- `run` takes every byte it is given, and leaves the state that `byte`
leaves taking them one at a time. -/
theorem run_spec (s : checksum.Internet) (r : Slice U8) :
    checksum.Internet.Insts.Fictionet_codecParseBytewise.run s r ⦃ p =>
      p.1.val = r.val.length ∧ p.2 = r.val.foldl ibyte s ⦄ := by
  unfold checksum.Internet.Insts.Fictionet_codecParseBytewise.run
  rcases hs : s.odd with _ | h
  · simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      bind_ok]
    apply WP.spec_mono (run_rest s r 0#usize (by simp) (Or.inl hs))
    rintro ⟨n, t⟩ ⟨hn, ht⟩
    exact ⟨hn, by rw [ht]; rfl⟩
  · simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, get_usize, bind_ok]
    rcases hr : r.val with _ | ⟨x, rest⟩
    · have h0 : (0#usize).val = 0 := by simp
      simp only [h0, List.getElem?_nil, bind_ok]
      apply WP.spec_mono (run_rest s r 0#usize (by simp) (Or.inr (by simp [hr])))
      rintro ⟨n, t⟩ ⟨hn, ht⟩
      exact ⟨by rw [hn, hr], by rw [ht, hr]; rfl⟩
    · have h0 : (0#usize).val = 0 := by simp
      simp only [h0, List.getElem?_cons_zero, byte_ok, bind_ok]
      apply WP.spec_mono (run_rest (ibyte s x) r 1#usize (by simp [hr])
        (Or.inl (ibyte_some s x h hs).1))
      rintro ⟨n, t⟩ ⟨hn, ht⟩
      exact ⟨by rw [hn, hr], by rw [ht, hr]; rfl⟩

/-- `Default::default` is `new`. -/
theorem default_spec :
    checksum.Internet.Insts.CoreDefaultDefault.default = ok { sum := 0#u16, odd := none } := rfl

/-- The checksum is never full: it takes every byte. -/
theorem full_spec (s : checksum.Internet) :
    checksum.Internet.Insts.Fictionet_codecParseBytewise.full s = ok false := rfl

theorem full_eq_false (s : checksum.Internet) : fullMeaning internetBytes s = false :=
  fullMeaning_of_eq _ _ _ (full_spec s)

theorem internet_feed (s : checksum.Internet) (l : List U8) :
    feed (fullMeaning internetBytes) ibyte s l = (l.foldl ibyte s, []) := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih =>
    simp only [feed, full_eq_false, Bool.false_eq_true, ↓reduceIte, ih, List.foldl_cons]

/-! ## Byte and run agree -/

/-- `Internet`'s three transitions agree: it is never full, `byte` is total,
and `run` takes every byte and leaves the state `byte` leaves. So the driver
gives the same state whatever cuts the input comes in (`pull_refines`). -/
theorem internet_lawful : Lawful internetBytes (fullMeaning internetBytes) ibyte where
  full_eq s := by rw [full_eq_false]; rfl
  byte_eq s b := byte_ok s b
  run_eq s r _ := by
    obtain ⟨⟨n, t⟩, hrun, hn, ht⟩ := ok_of_spec (run_spec s r)
    refine ⟨n, t, hrun, by simp only at hn; omega, ?_⟩
    simp only at hn ht
    rw [hn, List.take_length, internet_feed, ht]

/-! ## What the state holds -/

/-- The state holds the bytes `l` taken so far: `sum` is the one's-complement
sum of their whole words, and `odd` is the last byte while its word waits
for a low byte. -/
def Holds (t : checksum.Internet) (l : Bytes) : Prop :=
  match t.odd with
  | none => l.length % 2 = 0 ∧ t.sum.val = onesSum l
  | some h => ∃ front, l = front ++ [h] ∧ front.length % 2 = 0 ∧ t.sum.val = onesSum front

theorem holds_new : Holds { sum := 0#u16, odd := none } [] := by
  simp [Holds, onesSum, words16, foldCarries_of_lt]

theorem holds_byte (t : checksum.Internet) (l : Bytes) (b : U8) (h : Holds t l) :
    Holds (ibyte t b) (l ++ [b]) := by
  unfold Holds at h
  rcases ht : t.odd with _ | x
  · rw [ht] at h
    obtain ⟨he, hs⟩ := h
    unfold Holds
    rw [ibyte_none t b ht]
    exact ⟨l, rfl, he, hs⟩
  · rw [ht] at h
    obtain ⟨front, rfl, he, hs⟩ := h
    obtain ⟨ho, hv⟩ := ibyte_some t b x ht
    unfold Holds
    rw [ho]
    refine ⟨by simp; omega, ?_⟩
    rw [hv, hs, onesSum, onesSum, foldCarries_add_left, List.append_assoc,
      List.singleton_append, words16_sum_append _ _ he]
    simp [words16]

theorem holds_foldl (m : List U8) : ∀ (t : checksum.Internet) (l : Bytes), Holds t l →
    Holds (m.foldl ibyte t) (l ++ m) := by
  induction m with
  | nil => intro t l h; simpa using h
  | cons b m ih =>
    intro t l h
    rw [List.foldl_cons, show l ++ b :: m = (l ++ [b]) ++ m by simp]
    exact ih _ _ (holds_byte t l b h)

/-- `value` of a state holding `l` is the Internet checksum of `l`. -/
theorem value_holds (t : checksum.Internet) (l : Bytes) (h : Holds t l) :
    checksum.Internet.value t ⦃ v => v.val = internetChecksum l ⦄ := by
  apply WP.spec_mono (value_spec t)
  intro v hv
  rw [hv, internetChecksum]
  congr 1
  unfold Holds at h
  unfold pendingSum
  rcases ht : t.odd with _ | x
  · rw [ht] at h
    exact h.2
  · rw [ht] at h
    obtain ⟨front, rfl, he, hs⟩ := h
    simp only
    rw [hs, onesSum, onesSum, foldCarries_add_left, words16_sum_append _ _ he]
    simp [words16]

/-! ## The Internet checksum -/

/-- From `Internet::new()`, after taking any bytes, `value` is their Internet
checksum (RFC 1071). By `internet_lawful`, the bytes may come in any cuts,
each a byte or a run. -/
theorem internet_checksum (l : Bytes) :
    (do
      let s ← checksum.Internet.new
      checksum.Internet.value (feed (fullMeaning internetBytes) ibyte s l).1) ⦃ v =>
        v.val = internetChecksum l ⦄ := by
  rw [new_spec, bind_ok, internet_feed]
  exact value_holds _ _ (by simpa using holds_foldl l _ [] holds_new)

/-- `step` takes every byte an ordered source holds, as `byte` would one at
a time, and leaves the source empty. -/
theorem step_spec {I : Type} (src : fictionet_core.Source I U8) (held : I → List U8)
    (valid : I → Prop) (hI : Fifo src held valid) (s : checksum.Internet)
    (now : fictionet_core.Time) (i : I) (hi : valid i) :
    ∃ tick s1 i1, checksum.Internet.Insts.Fictionet_coreSMU8.step src s now i =
      ok (tick, s1, i1) ∧ valid i1 ∧ held i1 = [] ∧ s1 = (held i).foldl ibyte s := by
  obtain ⟨tick, s1, i1, hpull, hv, hf⟩ :=
    pull_refines internetBytes src (fullMeaning internetBytes) ibyte held valid
      internet_lawful hI s now i hi
  rw [internet_feed] at hf
  exact ⟨tick, s1, i1, hpull, hv, (Prod.mk.inj hf).2.symm, (Prod.mk.inj hf).1.symm⟩

/-- Constructing a piece and stepping the checksum consumes its whole buffer.
The state is the same byte fold used for arbitrary chunk boundaries. -/
theorem step_buffer {B : Type} (view : B → Slice U8)
    (asRef : core.convert.AsRef B (Slice U8))
    (hv : ∀ b, asRef.as_ref b = ok (view b)) (s : checksum.Internet)
    (now : fictionet_core.Time) (b : B) :
    ∃ p tick rest,
      fictionet_core.piece.Piece.new asRef b = ok p ∧
      checksum.Internet.Insts.Fictionet_coreSMU8.step
        (fictionet_core.piece.Piece.Insts.Fictionet_coreSourceU8 asRef) s now p =
        ok (tick, (view b).val.foldl ibyte s, rest) := by
  let p : fictionet_core.piece.Piece B := ⟨b, 0#usize, Slice.len (view b)⟩
  have hp : pieceValid view p := by simp [pieceValid, p]
  obtain ⟨tick, next, rest, hs, _, _, he⟩ := step_spec
    (fictionet_core.piece.Piece.Insts.Fictionet_coreSourceU8 asRef)
    (pieceHeld view) (pieceValid view) (piece_fifo view asRef hv) s now p hp
  have held : pieceHeld view p = (view b).val := by simp [pieceHeld, p, List.slice]
  rw [held] at he
  subst next
  exact ⟨p, tick, rest, piece_new asRef b (view b) (hv b), hs⟩

/-- From `Internet::new()`, one `step` over any ordered source, then `value`:
the Internet checksum of the bytes the source held. -/
theorem step_checksum {I : Type} (src : fictionet_core.Source I U8) (held : I → List U8)
    (valid : I → Prop) (hI : Fifo src held valid) (now : fictionet_core.Time) (i : I)
    (hi : valid i) :
    (do
      let s ← checksum.Internet.new
      let (_, s1, _) ← checksum.Internet.Insts.Fictionet_coreSMU8.step src s now i
      checksum.Internet.value s1) ⦃ v => v.val = internetChecksum (held i) ⦄ := by
  obtain ⟨tick, s1, i1, hstep, _, _, hs1⟩ := step_spec src held valid hI _ now i hi
  rw [new_spec, bind_ok, hstep, bind_ok]
  subst hs1
  exact value_holds _ _ (by simpa using holds_foldl (held i) _ [] holds_new)

/-- One call into the checksum: `byte` with one byte, or `run` with a run of
bytes. -/
inductive Call where
  | byte (b : U8)
  | run (r : Slice U8)

/-- The bytes a call gives. -/
def Call.bytes : Call → Bytes
  | .byte b => [b]
  | .run r => r.val

/-- The translated call. -/
def Call.apply (s : checksum.Internet) : Call → Result checksum.Internet
  | .byte b => checksum.Internet.Insts.Fictionet_codecParseBytewise.byte s b
  | .run r => do
    let p ← checksum.Internet.Insts.Fictionet_codecParseBytewise.run s r
    ok p.2

/-- The translated calls, in order. -/
def applyCalls : checksum.Internet → List Call → Result checksum.Internet
  | s, [] => ok s
  | s, c :: cs => do
    let t ← c.apply s
    applyCalls t cs

theorem apply_calls (cs : List Call) : ∀ s : checksum.Internet,
    applyCalls s cs ⦃ t => t = (cs.flatMap Call.bytes).foldl ibyte s ⦄ := by
  induction cs with
  | nil => intro s; simp [applyCalls]
  | cons c cs ih =>
    intro s
    cases c with
    | byte b =>
      simp only [applyCalls, Call.apply, byte_ok, bind_ok, List.flatMap_cons, Call.bytes,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact ih _
    | run r =>
      obtain ⟨⟨n, t⟩, hrun, _, ht⟩ := ok_of_spec (run_spec s r)
      simp only at ht
      simp only [applyCalls, Call.apply, hrun, bind_ok, List.flatMap_cons, Call.bytes,
        List.foldl_append]
      rw [← ht]
      exact ih t

/-- From `Internet::new()`, after any `byte` and `run` calls, `value` is the
Internet checksum (RFC 1071) of all the bytes given, in order. -/
theorem calls_checksum (cs : List Call) :
    (do
      let s ← checksum.Internet.new
      let t ← applyCalls s cs
      checksum.Internet.value t) ⦃ v => v.val = internetChecksum (cs.flatMap Call.bytes) ⦄ := by
  rw [new_spec, bind_ok]
  obtain ⟨t, ht, he⟩ := ok_of_spec (apply_calls cs { sum := 0#u16, odd := none })
  rw [ht, bind_ok, he]
  exact value_holds _ _ (by simpa using holds_foldl (cs.flatMap Call.bytes) _ [] holds_new)

#print axioms add_wide_spec
#print axioms fold_to_16_loop_spec
#print axioms fold_to_16_spec
#print axioms add_spec
#print axioms new_spec
#print axioms u128_from_be_bytes
#print axioms u32_to_be_bytes
#print axioms u128_to_be_bytes
#print axioms default_spec
#print axioms full_spec
#print axioms value_spec
#print axioms wide_word_spec
#print axioms chunks_exact_spec
#print axioms byte_spec
#print axioms run_loop0_spec
#print axioms run_loop1_spec
#print axioms run_spec
#print axioms internet_lawful
#print axioms step_spec
#print axioms step_buffer
#print axioms internet_checksum
#print axioms step_checksum
#print axioms calls_checksum

end CodecMeaning
