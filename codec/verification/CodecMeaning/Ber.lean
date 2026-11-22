import FictionetCodec.Groups.ber_Length_Insts_Fictionet_codecParseBytewise_full
import FictionetCodec.Groups.ber_Length_Insts_Fictionet_codecMachineSourceResultFedExtentLengthError_next

open Aeneas Aeneas.Std Result fictionet_codec

namespace CodecMeaning.Ber

/-- A short-form BER length is its first octet (X.690 section 8.1.3.4).
The same rule applies when the caller requests a shortest encoding. -/
theorem short_length {s : ber.Length} (hstart : s.left = 0#u8) (b : U8)
    (hb : b.val < 128) :
    ∃ n : Usize, n.val = b.val ∧
      ber.Length.advance_byte s b = ok (.Ok (some (.Definite n)), s) := by
  have hlo : 0#u8 ≤ b := by scalar_tac
  have hhi : b ≤ 127#u8 := by scalar_tac
  refine ⟨core.convert.num.FromUsizeU8.from b, ?_, ?_⟩
  · simp
  · simp only [ber.Length.advance_byte, hstart, hlo, hhi, ↓reduceIte, lift, bind_ok]

/-- The indefinite marker and reserved marker have different outcomes
(X.690 sections 8.1.3.5 and 8.1.3.6). The caller handles DER's ban on
indefinite lengths. -/
theorem length_markers {s : ber.Length} (hstart : s.left = 0#u8) :
    ber.Length.advance_byte s 128#u8 = ok (.Ok (some .Indefinite), s) ∧
      ber.Length.advance_byte s 255#u8 = ok (.Err .Reserved, s) := by
  constructor <;> simp only [ber.Length.advance_byte, hstart, ↓reduceIte] <;> rfl

/-- From a fresh parser, a short-form length produces exactly one final
extent and preserves its numerical value. -/
theorem read_short_length (limit : U8) (shortest : Bool) (b : U8) (hb : b.val < 128) :
    ∃ s t u n, ber.Length.new limit shortest = ok s ∧
      ber.Length.Insts.Fictionet_codecParseBytewise.byte s b = ok t ∧
      ber.Length.Insts.Fictionet_codecMachineSourceResultFedExtentLengthError.next t =
        ok (some (.Ok (.Last (.Definite n))), u) ∧ n.val = b.val := by
  let s : ber.Length := ⟨limit, shortest, 0#u8, false, 0#usize, false, none⟩
  obtain ⟨n, hn, hstep⟩ := short_length (s := s) rfl b hb
  let t : ber.Length := { s with given := true, out := some (.Ok (.Last (.Definite n))) }
  refine ⟨s, t, { t with out := none }, n, rfl, ?_, rfl, hn⟩
  simp only [ber.Length.Insts.Fictionet_codecParseBytewise.byte,
    ber.Length.Insts.Fictionet_codecParseBytewise.full, s, bind_ok, Bool.false_eq_true,
    ↓reduceIte]
  rw [show ber.Length.advance_byte
    ⟨limit, shortest, 0#u8, false, 0#usize, false, none⟩ b =
      ok (.Ok (some (.Definite n)), s) from hstep]
  simp only [bind_ok]
  rfl

end CodecMeaning.Ber
