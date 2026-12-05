import Http3Proofs.Lemmas.Integer

set_option autoImplicit false

/-! # Effect lemmas for QUIC's `varint::Integer` reader

Single owning `Effect` module for `quic.varint.Integer` operations used by
HTTP/3: `EMPTY`, `VarInt.parser`, `reset`, `default`, `next`, `take`, `full`,
and `byte`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic Wire

namespace Http3Rfc

theorem empty_fresh : IntFresh quic.varint.Integer.EMPTY := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [quic.varint.Integer.EMPTY]

theorem parser_eq : quic.varint.VarInt.parser = ok quic.varint.Integer.EMPTY := rfl

theorem reset_eq (s : quic.varint.Integer) :
    quic.varint.Integer.Insts.Fictionet_codecParseParseVarIntFlaw.reset s =
      ok quic.varint.Integer.EMPTY := rfl

theorem default_eq :
    quic.varint.Integer.Insts.CoreDefaultDefault.default = ok quic.varint.Integer.EMPTY := rfl

theorem int_next_eq (s : quic.varint.Integer) :
    quic.varint.Integer.Insts.Fictionet_codecMachineSourceResultFedVarIntFlaw.next s =
      ok (s.out, { s with out := none }) := rfl

/-- `take` on a reader with no octet yet. -/
theorem take_fresh (s : quic.varint.Integer) (h0 : s.have = 0#u8) (b i2 i3 : U8)
    (hi2 : b >>> 6#i32 = ok i2) (hi3 : 1#u8 <<< i2 = ok i3) :
    quic.varint.Integer.take s b =
      if core.num.U8.saturating_add 0#u8 1#u8 != i3 then
        ok (none, { s with value := core.convert.num.FromU64U8.from (b &&& 63#u8), «have» := core.num.U8.saturating_add 0#u8 1#u8, width := i3 })
      else
        ok (some { quic.varint.VarInt.EMPTY with value := core.convert.num.FromU64U8.from (b &&& 63#u8), width := i3 },
          { s with value := core.convert.num.FromU64U8.from (b &&& 63#u8), «have» := core.num.U8.saturating_add 0#u8 1#u8, width := i3, given := true }) := by
  unfold quic.varint.Integer.take
  rw [h0]
  simp only [↓reduceIte, hi2, hi3, bind_ok, lift]
  rfl

/-- The first octet: it selects the width and gives the low six bits. -/
theorem byte_fresh (s : quic.varint.Integer) (hs : IntFresh s) (b : U8) :
    ∃ s', quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte s b = ok s' ∧
      IntNext s' b [] := by
  have h0 : s.have = 0#u8 := UScalar.eq_of_val_eq hs.have_
  obtain ⟨i2, hi2, hi2v, -⟩ := Library.ok_of_spec
    (U8.ShiftRight_IScalar_spec b 6#i32 (by decide) (by decide))
  have hi2v' : i2.val = b.val / 64 := by rw [hi2v]; simp [Nat.shiftRight_eq_div_pow]
  have hi2lt : i2.val < 8 := by
    have : b.val < 256 := by scalar_tac
    omega
  obtain ⟨i3, hi3, hi3v, -⟩ := Library.ok_of_spec (U8.ShiftLeft_spec (1#u8) i2 hi2lt)
  have hi3v' : i3.val = widthOf b := by
    rw [hi3v, hi2v']
    unfold widthOf
    have hw := widthOf_le b
    unfold widthOf at hw
    have h1 : (1#u8).val = 1 := rfl
    rw [h1, Nat.one_shiftLeft]
    exact Nat.mod_eq_of_lt (by simp [U8.size, U8.numBits]; omega)
  have hand : (core.convert.num.FromU64U8.from (b &&& 63#u8)).val = b.val % 64 := by
    rw [core.convert.num.FromU64U8.from_val_eq, UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod b.val 6
  have hsat : (core.num.U8.saturating_add 0#u8 1#u8).val = 1 := by
    rw [core.num.U8.saturating_add_val_eq, u8_max]
    rfl
  have hbyte : ∀ c : Bool, (core.num.U8.saturating_add 0#u8 1#u8 != i3) = c →
      quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte s b =
        if c then
          ok { s with value := core.convert.num.FromU64U8.from (b &&& 63#u8), «have» := core.num.U8.saturating_add 0#u8 1#u8, width := i3 }
        else
          ok { s with value := core.convert.num.FromU64U8.from (b &&& 63#u8), «have» := core.num.U8.saturating_add 0#u8 1#u8, width := i3, given := true, out := some (.Ok (.Last { quic.varint.VarInt.EMPTY with value := core.convert.num.FromU64U8.from (b &&& 63#u8), width := i3 })) } := by
    intro c hc
    simp only [quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte,
      quic.varint.Integer.Insts.Fictionet_codecParseBytewise.full, hs.given, hs.out,
      Bool.false_eq_true, ↓reduceIte, core.option.Option.is_some, Option.isSome_none, bind_ok,
      take_fresh s h0 b i2 i3 hi2 hi3, hc]
    cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] <;> rfl
  rcases (show widthOf b = 1 ∨ 1 < widthOf b by have := widthOf_pos b; omega) with hw | hw
  · have hc : (core.num.U8.saturating_add 0#u8 1#u8 != i3) = false := by
      rw [u8_bne, hsat, hi3v', hw]; decide
    refine ⟨_, hbyte false hc, Or.inl ⟨{
      width_eq := by simp [hw]
      varint := { quic.varint.VarInt.EMPTY with value := core.convert.num.FromU64U8.from (b &&& 63#u8), width := i3 }
      out_eq := rfl
      val_eq := by simp [hand, accOf_nil]
      varint_width := by simp [hi3v']
    }⟩⟩
  · have hc : (core.num.U8.saturating_add 0#u8 1#u8 != i3) = true := by
      rw [u8_bne, hsat, hi3v']; simp; omega
    exact ⟨_, hbyte true hc, Or.inr {
      value := by simp [hand, accOf_nil]
      have_ := by simp [hsat]
      width := by simp [hi3v']
      short := by simp; omega
      given := hs.given
      out := hs.out
    }⟩

/-- A further octet: it is appended to the value. -/
theorem byte_more (s : quic.varint.Integer) (b : U8) (t : List U8) (hs : IntAt s b t)
    (c : U8) :
    ∃ s', quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte s c = ok s' ∧
      IntNext s' b (t ++ [c]) := by
  have hne0 : ¬ s.have = 0#u8 := by
    intro h
    have h1 := hs.have_
    rw [h] at h1
    have h0 : (0#u8).val = 0 := rfl
    omega
  have hshort := hs.short
  have hwle := widthOf_le b
  have hvlt : s.value.val < 2 ^ 54 := by
    rw [hs.value]
    have := accOf_lt b t
    have hp : 64 * 256 ^ t.length ≤ 2 ^ 54 := by
      have : t.length ≤ 6 :=
        Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_le hshort hwle))
      calc 64 * 256 ^ t.length ≤ 64 * 256 ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
            (by decide) this)
        _ = 2 ^ 54 := by norm_num
    exact Nat.lt_of_lt_of_le this hp
  obtain ⟨i2, hi2, hi2v, -⟩ := Library.ok_of_spec
    (U64.ShiftLeft_IScalar_spec s.value 8#i32 (by decide) (by decide))
  have hi2v' : i2.val = s.value.val * 256 := by
    rw [hi2v]
    simp only [Nat.shiftLeft_eq]
    have : (8#i32).toNat = 8 := rfl
    rw [this]
    exact Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)
  have hor : (i2 ||| core.convert.num.FromU64U8.from c).val = accOf b (t ++ [c]) := by
    rw [UScalar.val_or, core.convert.num.FromU64U8.from_val_eq, hi2v', accOf_snoc, ← hs.value]
    have hc : c.val < 2 ^ 8 := by scalar_tac
    rw [show s.value.val * 256 = s.value.val <<< 8 by simp [Nat.shiftLeft_eq]]
    exact (Nat.shiftLeft_add_eq_or_of_lt hc _).symm
  have hsat : (core.num.U8.saturating_add s.have 1#u8).val = t.length + 2 := by
    rw [core.num.U8.saturating_add_val_eq, hs.have_, u8_max]
    have : (1#u8).val = 1 := rfl
    rw [this]
    omega
  have htake : quic.varint.Integer.take s c =
      if core.num.U8.saturating_add s.have 1#u8 != s.width then
        ok (none, { s with value := i2 ||| core.convert.num.FromU64U8.from c, «have» := core.num.U8.saturating_add s.have 1#u8, width := s.width })
      else
        ok (some { quic.varint.VarInt.EMPTY with value := i2 ||| core.convert.num.FromU64U8.from c, width := s.width },
          { s with value := i2 ||| core.convert.num.FromU64U8.from c, «have» := core.num.U8.saturating_add s.have 1#u8, width := s.width, given := true }) := by
    unfold quic.varint.Integer.take
    simp only [hne0, ↓reduceIte, hi2, bind_ok, lift]
    rfl
  have hbyte : ∀ k : Bool, (core.num.U8.saturating_add s.have 1#u8 != s.width) = k →
      quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte s c =
        if k then
          ok { s with value := i2 ||| core.convert.num.FromU64U8.from c, «have» := core.num.U8.saturating_add s.have 1#u8, width := s.width }
        else
          ok { s with value := i2 ||| core.convert.num.FromU64U8.from c, «have» := core.num.U8.saturating_add s.have 1#u8, width := s.width, given := true, out := some (.Ok (.Last { quic.varint.VarInt.EMPTY with value := i2 ||| core.convert.num.FromU64U8.from c, width := s.width })) } := by
    intro k hk
    simp only [quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte,
      quic.varint.Integer.Insts.Fictionet_codecParseBytewise.full, hs.given, hs.out,
      Bool.false_eq_true, ↓reduceIte, core.option.Option.is_some, Option.isSome_none, bind_ok,
      htake, hk]
    cases k <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] <;> rfl
  by_cases hw : t.length + 2 = widthOf b
  · have hk : (core.num.U8.saturating_add s.have 1#u8 != s.width) = false := by
      rw [u8_bne, hsat, hs.width, hw]; simp
    exact ⟨_, hbyte false hk, Or.inl ⟨{
      width_eq := by simp; omega
      varint := { quic.varint.VarInt.EMPTY with value := i2 ||| core.convert.num.FromU64U8.from c, width := s.width }
      out_eq := rfl
      val_eq := hor
      varint_width := hs.width
    }⟩⟩
  · have hk : (core.num.U8.saturating_add s.have 1#u8 != s.width) = true := by
      rw [u8_bne, hsat, hs.width]; simp; omega
    exact ⟨_, hbyte true hk, Or.inr {
      value := hor
      have_ := by simp [hsat]
      width := hs.width
      short := by simp; omega
      given := hs.given
      out := hs.out
    }⟩

end Http3Rfc
