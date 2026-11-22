import QuicReaderFacts

/-! # The QUIC writer: the steps

What the translated `quic::wire::Writer` (`src/quic/wire.rs`) writes: each
step puts its octets at the writer's position and leaves the rest of the
room as it was. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic QuicReaderFacts

namespace QuicWriterFacts

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

set_option quotPrecheck false in
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

/-- The room with `data` put at `at`. -/
def put (out : List U8) (at' : Nat) (data : List U8) : List U8 :=
  out.take at' ++ data ++ out.drop (at' + data.length)

theorem setSlice_eq (out : List U8) (at' : Nat) (data : List U8)
    (h : at' + data.length ≤ out.length) : out.setSlice! at' data = put out at' data := by
  simp only [List.setSlice!, put]
  rw [Nat.min_eq_left (by omega), List.take_of_length_le (le_refl _)]

theorem put_length (out : List U8) (at' : Nat) (data : List U8)
    (h : at' + data.length ≤ out.length) : (put out at' data).length = out.length := by
  simp only [put, List.length_append, List.length_take, List.length_drop]
  omega

theorem put_written (out : List U8) (a : Nat) (d : List U8) (h : a ≤ out.length) :
    ((put out a d).drop a).take d.length = d := by
  simp only [put, List.append_assoc]
  rw [List.drop_left' (by simp; omega), List.take_left' rfl]

theorem put_prefix (out : List U8) (a : Nat) (d : List U8) (h : a ≤ out.length) :
    (put out a d).take a = out.take a := by
  simp only [put, List.append_assoc]
  rw [List.take_left' (by simp; omega)]

theorem put_suffix (out : List U8) (a : Nat) (d : List U8) (h : a ≤ out.length) :
    (put out a d).drop (a + d.length) = out.drop (a + d.length) := by
  simp only [put, List.append_assoc]
  rw [← List.drop_drop, List.drop_left' (by simp; omega), List.drop_left' rfl]

theorem writer_bytes_spec (w : quic.wire.Writer) (data : Slice U8) (hw : w.at.val ≤ w.out.length) :
    quic.wire.Writer.bytes w data ⦃ res w' _ =>
      match res with
      | .Ok _ => data.length ≤ w.out.length - w.at.val ∧ w'.at.val = w.at.val + data.length ∧
          w'.out.val = put w.out.val w.at.val data.val
      | .Err e => e = .Shape .Size ∧ w' = w ∧ w.out.length - w.at.val < data.length ⦄ := by
  unfold quic.wire.Writer.bytes
  have hs := sat_sub_val (Slice.len w.out) w.at
  simp only [lift, bind_ok]
  by_cases hc : w.out.length - w.at.val < data.length
  · have hc' : Slice.len data > core.num.Usize.saturating_sub (Slice.len w.out) w.at := by
      simp only [Slice.len] at hs ⊢; scalar_tac
    simp only [hc', ↓reduceIte, spec_ok]
    exact ⟨rfl, rfl, hc⟩
  · have hc' : ¬ Slice.len data > core.num.Usize.saturating_sub (Slice.len w.out) w.at := by
      simp only [Slice.len] at hs ⊢; scalar_tac
    simp only [hc', ↓reduceIte]
    step as ⟨stop, hstop⟩
    step as ⟨s, back, hsv, hsl, hback⟩
    have hl : s.length = data.length := by
      rw [hsl, hstop]; simp [Slice.len]
    step as ⟨s1, hs1⟩
    have hroom : w.at.val + data.val.length ≤ w.out.val.length := by
      simp only [Slice.length] at hc hw; omega
    refine ⟨by omega, by rw [hstop]; simp [Slice.len], ?_⟩
    rw [hback, hs1, Slice.setSlice!_val, setSlice_eq _ _ _ hroom]

theorem beBytes_length (k n : Nat) : (Wire.beBytes k n).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Wire.beBytes, ih]

/-- Drop the first `m` of `m + k` big-endian octets: the low `k`. -/
theorem beBytes_drop (n : Nat) : ∀ (m k : Nat), (Wire.beBytes (m + k) n).drop m = Wire.beBytes k n
  | 0, k => by simp
  | m + 1, k => by
    rw [show m + 1 + k = (m + k) + 1 by omega, Wire.beBytes, List.drop_succ_cons]
    exact beBytes_drop n m k

/-! The next three are `CodecMeaning.leBits`, `fromLEBytes_toNat` and
`fromBEBytes_toNat` of `codec/verification/meaning` (`Checksum.lean`),
copied: requiring that package here would add a dependency that the
generated Lake manifests of existing builds do not list. -/

/-- The number whose little-endian bytes are the list. -/
def leBits : List (BitVec 8) → Nat
  | [] => 0
  | b :: l => b.toNat + 256 * leBits l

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

theorem leBits_map (l : List U8) : leBits (l.map U8.bv) = Wire.leNat l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, leBits, Wire.leNat, ih]; rfl

theorem fromBEBytes_toNat (l : List U8) :
    (BitVec.fromBEBytes (l.map U8.bv)).toNat = Wire.beNat l := by
  rw [BitVec.fromBEBytes, BitVec.toNat_cast, ← List.map_reverse, fromLEBytes_toNat, leBits_map,
    Wire.leNat_eq_beNat_reverse, List.reverse_reverse]

/-- A 64-bit number's bytes are its eight network-order digits. -/
theorem u64_to_be_bytes (x : U64) :
    (core.num.U64.to_be_bytes x).val = Wire.beBytes 8 x.val := by
  have number : Wire.beNat (core.num.U64.to_be_bytes x).val = x.val := by
    have digits := core.num.U64.to_be_bytes.step_spec x
    simp only [lift, WP.spec_ok] at digits
    have mapped : (x.bv.toBEBytes.map (@UScalar.mk .U8)).map U8.bv = x.bv.toBEBytes := by
      rw [List.map_map]
      exact List.map_id _
    rw [digits, ← fromBEBytes_toNat, mapped]
    rw [BitVec.fromBEBytes, BitVec.toNat_cast, BitVec.toBEBytes, List.reverse_reverse]
    rw [BitVec.fromLEBytes_toLEBytes (w := 64) (by decide)]
    rfl
  have bytes := Wire.beBytes_beNat (core.num.U64.to_be_bytes x).val
  have size : (core.num.U64.to_be_bytes x).val.length = 8 := by simp
  rw [size, number] at bytes
  exact bytes.symm

theorem writer_number_spec (w : quic.wire.Writer) (value : U64) (width : Usize)
    (hw : w.at.val ≤ w.out.length) (h8 : width.val ≤ 8) :
    quic.wire.Writer.number w value width ⦃ res w' _ =>
      match res with
      | .Ok _ => width.val ≤ w.out.length - w.at.val ∧ w'.at.val = w.at.val + width.val ∧
          w'.out.val = put w.out.val w.at.val (Wire.beBytes width.val value.val)
      | .Err e => e = .Shape .Size ∧ w' = w ∧ w.out.length - w.at.val < width.val ⦄ := by
  unfold quic.wire.Writer.number
  have hb := u64_to_be_bytes value
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  step as ⟨s, hsv, hsl⟩
  have hdata : s.val = Wire.beBytes width.val value.val := by
    rw [hsv]
    simp only [Array.to_slice, hb, hi]
    have := beBytes_drop value.val (8 - width.val) width.val
    rw [show 8 - width.val + width.val = 8 by omega] at this
    exact this
  have hlen : s.length = width.val := by
    simp only [Slice.length, hdata, beBytes_length]
  step with writer_bytes_spec w s hw as ⟨res, w', back, hres⟩
  cases res with
  | Err e =>
    obtain ⟨he, hw', hlt⟩ := hres
    exact ⟨he, hw', by omega⟩
  | Ok u =>
    obtain ⟨hle, ha, hout⟩ := hres
    exact ⟨by omega, by omega, by rw [hout, hdata]⟩


/-- `VarInt::valid`: the width is one of the four and holds the value. -/
theorem valid_spec (v : quic.varint.VarInt) :
    quic.varint.VarInt.valid v ⦃ b => b = true ↔ ∃ k : Fin 4, v.width.val = 2 ^ k.val ∧
      v.value.val < 2 ^ (8 * 2 ^ k.val - 2) ⦄ := by
  unfold quic.varint.VarInt.valid
  split
  · rename_i hw
    step as ⟨i, hi, _⟩
    simp only [decide_eq_true_eq]
    rw [hw]
    have : i.val = 2 ^ 6 := by rw [hi]; simp [Nat.shiftLeft_eq, U64.size, U64.numBits]
    constructor
    · intro h; exact ⟨0, by decide, by simp only [UScalar.lt_equiv] at h; simpa [this] using h⟩
    · rintro ⟨k, hk, hv⟩
      fin_cases k <;> (first | exact absurd hk (by decide) |
        (simp only [decide_eq_true_eq, UScalar.lt_equiv, this]; simpa using hv))
  · rename_i hw
    step as ⟨i, hi, _⟩
    simp only [decide_eq_true_eq]
    rw [hw]
    have : i.val = 2 ^ 14 := by rw [hi]; simp [Nat.shiftLeft_eq, U64.size, U64.numBits]
    constructor
    · intro h; exact ⟨1, by decide, by simp only [UScalar.lt_equiv] at h; simpa [this] using h⟩
    · rintro ⟨k, hk, hv⟩
      fin_cases k <;> (first | exact absurd hk (by decide) |
        (simp only [decide_eq_true_eq, UScalar.lt_equiv, this]; simpa using hv))
  · rename_i hw
    step as ⟨i, hi, _⟩
    simp only [decide_eq_true_eq]
    rw [hw]
    have : i.val = 2 ^ 30 := by rw [hi]; simp [Nat.shiftLeft_eq, U64.size, U64.numBits]
    constructor
    · intro h; exact ⟨2, by decide, by simp only [UScalar.lt_equiv] at h; simpa [this] using h⟩
    · rintro ⟨k, hk, hv⟩
      fin_cases k <;> (first | exact absurd hk (by decide) |
        (simp only [decide_eq_true_eq, UScalar.lt_equiv, this]; simpa using hv))
  · rename_i hw
    step as ⟨i, hi, _⟩
    simp only [decide_eq_true_eq]
    rw [hw]
    have : i.val = 2 ^ 62 := by rw [hi]; simp [Nat.shiftLeft_eq, U64.size, U64.numBits]
    constructor
    · intro h; exact ⟨3, by decide, by simp only [UScalar.lt_equiv] at h; simpa [this] using h⟩
    · rintro ⟨k, hk, hv⟩
      fin_cases k <;> (first | exact absurd hk (by decide) |
        (simp only [decide_eq_true_eq, UScalar.lt_equiv, this]; simpa using hv))
  · rename_i h1 h2 h4 h8
    simp only [spec_ok, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro k hk
    exfalso
    fin_cases k
    · exact h1 (UScalar.eq_of_val_eq (by have e := hk; simp at e; rw [e]; decide))
    · exact h2 (UScalar.eq_of_val_eq (by have e := hk; simp at e; rw [e]; decide))
    · exact h4 (UScalar.eq_of_val_eq (by have e := hk; simp at e; rw [e]; decide))
    · exact h8 (UScalar.eq_of_val_eq (by have e := hk; simp at e; rw [e]; decide))

/-- `Writer::varint`: the value in the width it carries, under the two bits
that say the width, when the width holds it and the room does. -/
theorem writer_varint_spec (w : quic.wire.Writer) (v : quic.varint.VarInt)
    (hw : w.at.val ≤ w.out.length) :
    quic.wire.Writer.varint w v ⦃ res w' _ =>
      match res with
      | .Ok _ => ∃ k : Fin 4, v.width.val = 2 ^ k.val ∧ v.value.val < 2 ^ (8 * 2 ^ k.val - 2) ∧
          v.width.val ≤ w.out.length - w.at.val ∧ w'.at.val = w.at.val + v.width.val ∧
          w'.out.val = put w.out.val w.at.val
            (Wire.beBytes v.width.val (k.val * 2 ^ (8 * 2 ^ k.val - 2) + v.value.val))
      | .Err e => e = .Shape .Size ∧ w' = w ∧
          ((¬ ∃ k : Fin 4, v.width.val = 2 ^ k.val ∧ v.value.val < 2 ^ (8 * 2 ^ k.val - 2)) ∨
            w.out.length - w.at.val < v.width.val) ⦄ := by
  unfold quic.wire.Writer.varint
  step with valid_spec v as ⟨b, hb⟩
  split
  · rename_i hbt
    obtain ⟨k, hk, hv⟩ := hb.mp hbt
    simp only [lift, bind_ok]
    have hwidth : (core.convert.num.FromUsizeU8.from v.width).val = v.width.val :=
      core.convert.num.FromUsizeU8.from_val_eq _
    have tail : ∀ tag : U64, tag.val = k.val * 2 ^ (8 * 2 ^ k.val - 2) →
        (do
          let (r, self1, number_back) ← w.number (v.value ||| tag)
            (core.convert.num.FromUsizeU8.from v.width)
          ok (r, self1, fun self2 => ({ out := (number_back self2).out, «at» := w.at } :
            quic.wire.Writer))) ⦃ res w' _ =>
          match res with
          | .Ok _ => ∃ k : Fin 4, v.width.val = 2 ^ k.val ∧ v.value.val < 2 ^ (8 * 2 ^ k.val - 2) ∧
              v.width.val ≤ w.out.length - w.at.val ∧ w'.at.val = w.at.val + v.width.val ∧
              w'.out.val = put w.out.val w.at.val
                (Wire.beBytes v.width.val (k.val * 2 ^ (8 * 2 ^ k.val - 2) + v.value.val))
          | .Err e => e = .Shape .Size ∧ w' = w ∧
              ((¬ ∃ k : Fin 4, v.width.val = 2 ^ k.val ∧ v.value.val < 2 ^ (8 * 2 ^ k.val - 2)) ∨
                w.out.length - w.at.val < v.width.val) ⦄ := by
      intro tag htag2
      have hor : (v.value ||| tag).val = k.val * 2 ^ (8 * 2 ^ k.val - 2) + v.value.val := by
        rw [UScalar.val_or, htag2, Nat.lor_comm, Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hv]
      have h8 : (core.convert.num.FromUsizeU8.from v.width).val ≤ 8 := by
        rw [hwidth, hk]
        fin_cases k <;> simp
      step with writer_number_spec w (v.value ||| tag) (core.convert.num.FromUsizeU8.from v.width)
        hw h8 as ⟨res, w', back, hres⟩
      cases res with
      | Err e =>
        obtain ⟨he, hw', hlt⟩ := hres
        exact ⟨he, hw', Or.inr (by rw [hwidth] at hlt; exact hlt)⟩
      | Ok u =>
        obtain ⟨hle, ha, hout⟩ := hres
        refine ⟨k, hk, hv, by rw [hwidth] at hle; exact hle, by rw [ha, hwidth], ?_⟩
        rw [hout, hwidth, hor]
    split
    · rename_i h1
      have : k = 0 := by
        have e : v.width.val = 1 := by rw [h1]; decide
        fin_cases k <;> simp_all
      subst this
      rw [bind_ok]
      exact tail 0#u64 (by simp)
    · rename_i h2
      have : k = 1 := by
        have e : v.width.val = 2 := by rw [h2]; decide
        fin_cases k <;> simp_all
      subst this
      rw [bind_ok]
      exact tail 16384#u64 (by simp)
    · rename_i h4
      have : k = 2 := by
        have e : v.width.val = 4 := by rw [h4]; decide
        fin_cases k <;> simp_all
      subst this
      rw [bind_ok]
      exact tail 2147483648#u64 (by simp)
    · rename_i h1 h2 h4
      have : k = 3 := by
        fin_cases k
        · exfalso; exact h1 (UScalar.eq_of_val_eq (by have e := hk; simp at e; rw [e]; decide))
        · exfalso; exact h2 (UScalar.eq_of_val_eq (by have e := hk; simp at e; rw [e]; decide))
        · exfalso; exact h4 (UScalar.eq_of_val_eq (by have e := hk; simp at e; rw [e]; decide))
        · rfl
      subst this
      rw [bind_ok]
      exact tail 13835058055282163712#u64 (by simp)
  · rename_i hbf
    simp only [spec_ok]
    refine ⟨rfl, rfl, Or.inl ?_⟩
    intro hex
    exact hbf (hb.mpr hex)

end QuicWriterFacts
