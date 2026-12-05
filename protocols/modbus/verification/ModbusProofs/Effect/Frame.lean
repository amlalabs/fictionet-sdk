import ModbusProofs.Effect.Header

/-! # Effect lemmas for MBAP framing

Per-function effects for `modbus.frame_header` and `modbus.frame`. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus

namespace ModbusEffect

/-- Outcome of `modbus.frame_header h available`, with spans described by
their bounds instead of native record literals. -/
inductive FrameHeaderOutcome (h : modbus.Header) (available : Usize) : modbus.Frame → Prop
  | lengthTooSmall :
      (word16 h.length).val < 2 →
      FrameHeaderOutcome h available (.LengthTooSmall (word16 h.length))
  | lengthTooLarge :
      ¬ (word16 h.length).val < 2 →
      254 < (word16 h.length).val →
      FrameHeaderOutcome h available (.LengthTooLarge (word16 h.length))
  | needMore :
      ¬ (word16 h.length).val < 2 →
      ¬ 254 < (word16 h.length).val →
      available.val < 6 + (word16 h.length).val →
      FrameHeaderOutcome h available .NeedMore
  | adu (p : parse.Span) (e : Usize) :
      ¬ (word16 h.length).val < 2 →
      ¬ 254 < (word16 h.length).val →
      ¬ available.val < 6 + (word16 h.length).val →
      SpanIs p 7 (6 + (word16 h.length).val) →
      e.val = 6 + (word16 h.length).val →
      FrameHeaderOutcome h available (.Adu h p e)

theorem frame_header_effect (h : modbus.Header) (available : Usize) :
    ∃ r, modbus.frame_header h available = ok r ∧ FrameHeaderOutcome h available r := by
  unfold modbus.frame_header
  rw [u16_get_eq, bind_ok]
  by_cases hs : (word16 h.length).val < 2
  · have hh : word16 h.length < 2#u16 := hs
    simp only [hh, ↓reduceIte]
    exact ⟨_, rfl, .lengthTooSmall hs⟩
  · have hh : ¬ word16 h.length < 2#u16 := hs
    simp only [hh, ↓reduceIte]
    by_cases hb : 254 < (word16 h.length).val
    · have hh' : word16 h.length > 254#u16 := hb
      simp only [hh', ↓reduceIte]
      exact ⟨_, rfl, .lengthTooLarge hs hb⟩
    · have hh' : ¬ word16 h.length > 254#u16 := hb
      simp only [hh', ↓reduceIte]
      have hc : (UScalar.cast .Usize (word16 h.length)).val = (word16 h.length).val := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
        have := (word16 h.length).hmax
        scalar_tac
      have hmax : 6 + (word16 h.length).val ≤ Usize.max := by scalar_tac
      obtain ⟨n, hn, hnv⟩ := Library.ok_of_spec (Usize.add_spec (x := 6#usize)
        (y := UScalar.cast .Usize (word16 h.length)) (by rw [hc]; exact hmax))
      simp only [lift, bind_ok, hn]
      have hnv' : n.val = 6 + (word16 h.length).val := by simpa [hc] using hnv
      by_cases hm : available.val < 6 + (word16 h.length).val
      · have hlt : available < n := by
          show available.val < n.val
          omega
        simp only [hlt, ↓reduceIte]
        exact ⟨_, rfl, .needMore hs hb hm⟩
      · have hlt : ¬ available < n := by
          show ¬ available.val < n.val
          omega
        simp only [hlt, ↓reduceIte]
        exact ⟨_, rfl, .adu _ n hs hb hm ⟨by simp [modbus.HEADER_LEN], hnv'⟩ hnv'⟩

theorem frame_effect (sl : Slice U8) :
    modbus.frame sl = if sl.val.length < 7 then ok .NeedMore
      else modbus.frame_header (headerValue sl.val) (Slice.len sl) := by
  unfold modbus.frame
  rw [header_read_effect, bind_ok]
  by_cases h7 : sl.val.length < 7 <;> simp [h7]

end ModbusEffect
