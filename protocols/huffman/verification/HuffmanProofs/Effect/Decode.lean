module

public import HuffmanProofs.Effect.Table
import all FictionetProtoHuffman.Groups.huffman_Decode_Insts_CoreDefaultDefault_default
import all FictionetProtoHuffman.Groups.huffman_Decode_Insts_Fictionet_codecParseBytewise_byte
import all FictionetProtoHuffman.Groups.huffman_Decode_Insts_Fictionet_codecParseBytewise_full
import all FictionetProtoHuffman.Groups.huffman_Decode_end
import all FictionetProtoHuffman.Groups.huffman_Decode_new
import all FictionetProtoHuffman.Groups.huffman_Decode_reset
import all FictionetProtoHuffman.Groups.huffman_Decode_symbol

@[expose] public section

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_huffman

namespace HuffmanProofs.Effect

/-- Initial field values established by `Decode::new`. -/
structure DecodeInit (d : huffman.Decode) : Prop where
  stateZero : d.state.val = 0
  countZero : d.count.val = 0
  noError : d.error = false
  notFailed : d.failed = false
  notEnded : d.ended = false

theorem decode_new_effect :
    ∃ d, huffman.Decode.new = ok d ∧ DecodeInit d :=
  ⟨_, rfl, {
    stateZero := rfl
    countZero := rfl
    noError := rfl
    notFailed := rfl
    notEnded := rfl
  }⟩

theorem decode_default_effect :
    huffman.Decode.Insts.CoreDefaultDefault.default = huffman.Decode.new := by
  unfold huffman.Decode.Insts.CoreDefaultDefault.default
  rfl

theorem decode_reset_effect (d : huffman.Decode) :
    huffman.Decode.reset d = huffman.Decode.new := by
  unfold huffman.Decode.reset
  rfl

def decodeFull (d : huffman.Decode) : Bool :=
  decide (d.count.val ≠ 0) || d.error || d.failed || d.ended

theorem decode_full_effect (d : huffman.Decode) :
    huffman.Decode.Insts.Fictionet_codecParseBytewise.full d = ok (decodeFull d) := by
  unfold huffman.Decode.Insts.Fictionet_codecParseBytewise.full decodeFull
  by_cases hc : d.count.val = 0
  · have : ¬ d.count != 0#u8 := by simp; scalar_tac
    simp only [this, hc]
    cases d.error <;> simp
  · have : d.count != 0#u8 := by simp; scalar_tac
    simp [this, hc]

theorem decode_byte_full_effect (d : huffman.Decode) (b : U8) (hf : decodeFull d = true) :
    huffman.Decode.Insts.Fictionet_codecParseBytewise.byte d b = ok d := by
  unfold huffman.Decode.Insts.Fictionet_codecParseBytewise.byte
  rw [decode_full_effect, hf]
  simp only [bind_ok, ↓reduceIte]

/-- Byte transition when the high nibble hits `FAIL`. -/
structure ByteHighFail (d : huffman.Decode) (b : U8) (d' : huffman.Decode) : Prop where
  highFail : rowNat d.state.val (b.val / 16) = 65535
  countEq : d'.count = d.count
  errorTrue : d'.error = true
  failedTrue : d'.failed = true
  endedEq : d'.ended = d.ended

/-- Byte transition when the high nibble succeeds and the low nibble hits `FAIL`. -/
structure ByteLowFail (d : huffman.Decode) (b : U8) (d' : huffman.Decode) : Prop where
  highVal : rowNat d.state.val (b.val / 16) ≠ 65535
  lowFail : rowNat (rowNat d.state.val (b.val / 16) % 256) (b.val % 16) = 65535
  countVal : d'.count.val = if rowNat d.state.val (b.val / 16) % 256 < 15 then 1 else 0
  firstVal : d'.first.val = rowNat d.state.val (b.val / 16) / 256 % 256
  errorTrue : d'.error = true
  failedTrue : d'.failed = true
  endedEq : d'.ended = d.ended

/-- Byte transition when both nibbles succeed. -/
structure ByteBothOk (d : huffman.Decode) (b : U8) (d' : huffman.Decode) : Prop where
  highOk : rowNat d.state.val (b.val / 16) ≠ 65535
  lowOk : rowNat (rowNat d.state.val (b.val / 16) % 256) (b.val % 16) ≠ 65535
  stateVal : d'.state.val = rowNat (rowNat d.state.val (b.val / 16) % 256) (b.val % 16) % 256
  countVal : d'.count.val =
    (if rowNat d.state.val (b.val / 16) % 256 < 15 then 1 else 0) +
      (if rowNat (rowNat d.state.val (b.val / 16) % 256) (b.val % 16) % 256 < 15 then 1 else 0)
  firstIfHigh : rowNat d.state.val (b.val / 16) % 256 < 15 →
    d'.first.val = rowNat d.state.val (b.val / 16) / 256 % 256
  secondIfHigh : rowNat d.state.val (b.val / 16) % 256 < 15 →
    d'.second.val = rowNat (rowNat d.state.val (b.val / 16) % 256) (b.val % 16) / 256 % 256
  firstIfNoHigh : ¬ rowNat d.state.val (b.val / 16) % 256 < 15 →
    d'.first.val = rowNat (rowNat d.state.val (b.val / 16) % 256) (b.val % 16) / 256 % 256
  errorEq : d'.error = d.error
  failedEq : d'.failed = d.failed
  endedEq : d'.ended = d.ended

/-- Outcome of `Decode::byte` when the decoder is not full. -/
inductive ByteStep (d : huffman.Decode) (b : U8) (d' : huffman.Decode) : Prop where
  | highFail (h : ByteHighFail d b d')
  | lowFail (h : ByteLowFail d b d')
  | bothOk (h : ByteBothOk d b d')

theorem decode_byte_open_effect (d : huffman.Decode) (b : U8) (hf : decodeFull d = false) :
    ∃ d', huffman.Decode.Insts.Fictionet_codecParseBytewise.byte d b = ok d' ∧
      ByteStep d b d' := by
  have hfull := decode_full_effect d
  rw [hf] at hfull
  obtain ⟨n1, hn1, hn1v, _⟩ := ok_of_spec (U8.ShiftRight_IScalar_spec b 4#i32 (by decide) (by decide))
  have h4 : (4#i32).toNat = 4 := rfl
  rw [h4, Nat.shiftRight_eq_div_pow] at hn1v
  have hbl := u8_lt b
  obtain ⟨high, hhigh, hhv⟩ := row_effect d.state n1 (by rw [hn1v]; simp; omega)
  rw [hn1v] at hhv
  simp only [Nat.reducePow] at hhv
  unfold huffman.Decode.Insts.Fictionet_codecParseBytewise.byte
  simp only [hfull, hn1, hhigh, bind_ok, Bool.false_eq_true, ↓reduceIte]
  by_cases hr : rowNat d.state.val (b.val / 16) = 65535
  · have hfail : high = huffman.FAIL := by
      rw [fail_eq]
      exact UScalar.val_eq_imp _ _ (by rw [hhv, hr]; rfl)
    simp only [hfail, ↓reduceIte]
    exact ⟨_, rfl, .highFail {
      highFail := hr
      countEq := rfl
      errorTrue := rfl
      failedTrue := rfl
      endedEq := rfl
    }⟩
  have hne : high ≠ huffman.FAIL := by
    rw [fail_eq]
    intro h
    apply hr
    rw [← hhv, h]
    rfl
  simp only [hne, ↓reduceIte]
  obtain ⟨e, he_, hev⟩ := emits_effect high
  obtain ⟨i2, hi2, hi2v, _⟩ := ok_of_spec (U16.ShiftRight_IScalar_spec high 8#i32 (by decide) (by decide))
  have h8 : (8#i32).toNat = 8 := rfl
  rw [h8, Nat.shiftRight_eq_div_pow] at hi2v
  have hlo : (b &&& 15#u8).val = b.val % 16 := by
    rw [UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod b.val 4
  have hmid : (UScalar.cast .U8 high).val = high.val % 256 := cast_u8_of_u16 high
  obtain ⟨low, hlow, hlv⟩ := row_effect (UScalar.cast .U8 high) (b &&& 15#u8) (by rw [hlo]; omega)
  rw [hmid, hlo, hhv] at hlv
  simp only [lift, he_, hi2, hlow, bind_ok]
  have hfirst : (UScalar.cast .U8 e).val = e.val :=
    cast_u8_of_usize_small e (by rw [hev]; split <;> omega)
  have hi2c : (UScalar.cast .U8 i2).val = rowNat d.state.val (b.val / 16) / 256 % 256 := by
    rw [cast_u8_of_u16, hi2v, hhv]
  by_cases hr2 : rowNat (rowNat d.state.val (b.val / 16) % 256) (b.val % 16) = 65535
  · have hfail2 : low = huffman.FAIL := by
      rw [fail_eq]
      exact UScalar.val_eq_imp _ _ (by rw [hlv, hr2]; rfl)
    simp only [hfail2, ↓reduceIte]
    exact ⟨_, rfl, .lowFail {
      highVal := hr
      lowFail := hr2
      countVal := by simpa only [hhv] using hfirst.trans hev
      firstVal := hi2c
      errorTrue := rfl
      failedTrue := rfl
      endedEq := rfl
    }⟩
  have hne2 : low ≠ huffman.FAIL := by
    rw [fail_eq]
    intro h
    apply hr2
    rw [← hlv, h]
    rfl
  simp only [hne2, ↓reduceIte]
  obtain ⟨e2, he2, he2v⟩ := emits_effect low
  obtain ⟨j2, hj2, hj2v, _⟩ := ok_of_spec (U16.ShiftRight_IScalar_spec low 8#i32 (by decide) (by decide))
  rw [h8, Nat.shiftRight_eq_div_pow] at hj2v
  have hj2c : (UScalar.cast .U8 j2).val =
      rowNat (rowNat d.state.val (b.val / 16) % 256) (b.val % 16) / 256 % 256 := by
    rw [cast_u8_of_u16, hj2v, hlv]
  have hsecond : (UScalar.cast .U8 e2).val = e2.val :=
    cast_u8_of_usize_small e2 (by rw [he2v]; split <;> omega)
  obtain ⟨c, hcadd, hcv⟩ := ok_of_spec (U8.add_spec (x := UScalar.cast .U8 e) (y := UScalar.cast .U8 e2)
    (by rw [hfirst, hsecond, hev, he2v]; split <;> split <;> simp <;> scalar_tac))
  have hcount : c.val =
      (if rowNat d.state.val (b.val / 16) % 256 < 15 then 1 else 0) +
        (if rowNat (rowNat d.state.val (b.val / 16) % 256) (b.val % 16) % 256 < 15 then 1 else 0) := by
    rw [hcv, hfirst, hsecond, hev, he2v, hhv, hlv]
  have hstVal : (UScalar.cast .U8 low).val =
      rowNat (rowNat d.state.val (b.val / 16) % 256) (b.val % 16) % 256 := by
    rw [cast_u8_of_u16, hlv]
  by_cases h0 : UScalar.cast .U8 e = 0#u8
  · have he0 : e.val = 0 := by rw [← hfirst, h0]; rfl
    have hhs : ¬ rowNat d.state.val (b.val / 16) % 256 < 15 := by
      rw [hev, hhv] at he0
      split at he0 <;> simp_all
    have hcadd0 : 0#u8 + UScalar.cast .U8 e2 = ok c := by rwa [h0] at hcadd
    simp only [h0, ↓reduceIte, hj2, bind_ok, he2, hcadd0]
    exact ⟨_, rfl, .bothOk {
      highOk := hr
      lowOk := hr2
      stateVal := hstVal
      countVal := hcount
      firstIfHigh := fun h => absurd h hhs
      secondIfHigh := fun h => absurd h hhs
      firstIfNoHigh := fun _ => hj2c
      errorEq := rfl
      failedEq := rfl
      endedEq := rfl
    }⟩
  · have he1 : e.val = 1 := by
      rw [hev]
      split
      · rfl
      · exfalso
        apply h0
        apply UScalar.val_eq_imp
        rw [hfirst, hev]
        simp_all
    have hhs : rowNat d.state.val (b.val / 16) % 256 < 15 := by
      rw [hev, hhv] at he1
      split at he1 <;> simp_all
    simp only [h0, ↓reduceIte, hj2, bind_ok, he2, hcadd]
    exact ⟨_, rfl, .bothOk {
      highOk := hr
      lowOk := hr2
      stateVal := hstVal
      countVal := hcount
      firstIfHigh := fun _ => hi2c
      secondIfHigh := fun _ => hj2c
      firstIfNoHigh := fun h => absurd hhs h
      errorEq := rfl
      failedEq := rfl
      endedEq := rfl
    }⟩

/-- `next` emitting one buffered symbol. -/
structure NextEmit (d : huffman.Decode) (r : Option (core.result.Result U8 huffman.Error))
    (d' : huffman.Decode) : Prop where
  countNz : d.count.val ≠ 0
  resEq : r = some (.Ok d.first)
  countStep : d'.count.val + 1 = d.count.val
  firstEq : d'.first = d.second
  stateEq : d'.state = d.state
  errorEq : d'.error = d.error
  failedEq : d'.failed = d.failed
  endedEq : d'.ended = d.ended

/-- `next` reporting a deferred EOS code error. -/
structure NextErr (d : huffman.Decode) (r : Option (core.result.Result U8 huffman.Error))
    (d' : huffman.Decode) : Prop where
  countZero : d.count.val = 0
  errorTrue : d.error = true
  resEq : r = some (.Err .Code)
  countAfter : d'.count.val = 0
  errorAfter : d'.error = false
  stateEq : d'.state = d.state
  failedEq : d'.failed = d.failed
  endedEq : d'.ended = d.ended

/-- `next` returning `none` with the decoder unchanged. -/
structure NextNone (d : huffman.Decode) (r : Option (core.result.Result U8 huffman.Error))
    (d' : huffman.Decode) : Prop where
  countZero : d.count.val = 0
  errorFalse : d.error = false
  resEq : r = none
  stateUnchanged : d' = d

/-- Outcome of `Decode::symbol`. -/
inductive NextStep (d : huffman.Decode) (r : Option (core.result.Result U8 huffman.Error))
    (d' : huffman.Decode) : Prop where
  | emit (h : NextEmit d r d')
  | err (h : NextErr d r d')
  | none (h : NextNone d r d')

theorem decode_next_effect (d : huffman.Decode) :
    ∃ r d', huffman.Decode.symbol d = ok (r, d') ∧
      NextStep d r d' := by
  unfold huffman.Decode.symbol
  by_cases h0 : d.count.val = 0
  · have : ¬ d.count != 0#u8 := by simp; scalar_tac
    simp only [this]
    cases hE : d.error
    · exact ⟨_, _, rfl, .none {
        countZero := h0
        errorFalse := hE
        resEq := rfl
        stateUnchanged := rfl
      }⟩
    · exact ⟨_, _, rfl, .err {
        countZero := h0
        errorTrue := hE
        resEq := rfl
        countAfter := h0
        errorAfter := rfl
        stateEq := rfl
        failedEq := rfl
        endedEq := rfl
      }⟩
  · have : d.count != 0#u8 := by simp; scalar_tac
    simp only [this, ↓reduceIte]
    obtain ⟨c, hcs, hcv⟩ := ok_of_spec (U8.sub_spec (x := d.count) (y := 1#u8) (by simp; omega))
    simp only [hcs, bind_ok]
    exact ⟨_, _, rfl, .emit {
      countNz := h0
      resEq := rfl
      countStep := by simp only; rw [hcv.1]; simp; omega
      firstEq := rfl
      stateEq := rfl
      errorEq := rfl
      failedEq := rfl
      endedEq := rfl
    }⟩

/-- Outcome of `Decode::end`. -/
inductive EndStep (d : huffman.Decode) (r : core.result.Result Unit huffman.Error)
    (d' : huffman.Decode) : Prop where
  | failed : d.failed = true → r = .Err .Code → d' = d → EndStep d r d'
  | ok : d.failed = false → isPadded d.state.val → r = .Ok () →
      d' = { d with ended := true } → EndStep d r d'
  | padErr : d.failed = false → ¬ isPadded d.state.val → r = .Err (padErrVal d.state.val) →
      d' = d → EndStep d r d'

theorem decode_end_effect (d : huffman.Decode) :
    ∃ r d', huffman.Decode.end d = ok (r, d') ∧ EndStep d r d' := by
  unfold huffman.Decode.end
  by_cases hf : d.failed = true
  · exact ⟨.Err .Code, d, by simp [hf], .failed hf rfl rfl⟩
  · have hff : d.failed = false := by simpa using hf
    simp only [hff, Bool.false_eq_true, ↓reduceIte, padding_effect, bind_ok]
    by_cases hp : isPadded d.state.val
    · exact ⟨.Ok (), { d with ended := true }, by simp [hp, hff], .ok hff hp rfl rfl⟩
    · exact ⟨.Err (padErrVal d.state.val), d, by simp [hp], .padErr hff hp rfl rfl⟩

end HuffmanProofs.Effect
