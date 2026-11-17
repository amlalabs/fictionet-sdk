module

public import HuffmanRefines.Decode
public import Driver
import all FictionetProtoHuffman.Groups.huffman_Decode_Insts_Fictionet_codecParseBytewise_byte

/-! The translated streaming entry point takes exactly the prefix described
by the byte decoder, over every ordered source and every input string. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_huffman
open CodecInputProofs
open Fictionet.Spec.Huffman.Facts

@[expose] public section

namespace HuffmanRefines

abbrev decoder := huffman.Decode.Insts.Fictionet_codecParseBytewise

def full (d : huffman.Decode) : Bool :=
  decide (d.count.val ≠ 0) || d.error || d.failed || d.ended

noncomputable def advance : huffman.Decode → U8 → huffman.Decode := byteMeaning decoder

/-- Construction and byte transitions establish a bit interpretation, retained
while symbols are drained. At most two symbols are held for the caller. -/
def Streaming (d : huffman.Decode) : Prop :=
  d.count.val ≤ 2 ∧ (d.failed = false →
    d.error = false ∧ ∃ data out, Holds data out d.state.val)

theorem ready_streaming {data out : List UInt8} {d : huffman.Decode}
    (h : Ready data out d) : Streaming d :=
  ⟨by have := h.1; omega, fun _ => ⟨h.2.1, data, out, h.2.2.2.2⟩⟩

theorem new_streaming : ∃ d, huffman.Decode.new = ok d ∧ Streaming d := by
  obtain ⟨d, hn, hr⟩ := new_spec
  exact ⟨d, hn, ready_streaming hr⟩

theorem reset_streaming (d : huffman.Decode) :
    ∃ d', huffman.Decode.reset d = ok d' ∧ Streaming d' := by
  rw [reset_spec]
  exact new_streaming

theorem open_ready {d : huffman.Decode} (hd : Streaming d) (h : full d = false) :
    ∃ data out, Ready data out d := by
  simp only [full, Bool.or_eq_false_iff, decide_eq_false_iff_not, ne_eq,
    Classical.not_not] at h
  obtain ⟨_, data, out, hh⟩ := hd.2 h.1.2
  exact ⟨data, out, h.1.1.1, h.1.1.2, h.1.2, h.2, hh⟩

theorem byte_full (d : huffman.Decode) (b : U8) (h : full d = true) :
    decoder.byte d b = ok d := by
  change huffman.Decode.Insts.Fictionet_codecParseBytewise.byte d b = ok d
  rw [huffman.Decode.Insts.Fictionet_codecParseBytewise.byte, full_spec]
  change (do let f ← ok (full d); if f then ok d else _) = ok d
  simp [h]

theorem byte_streaming (d : huffman.Decode) (hd : Streaming d) (b : U8) :
    ∃ d', decoder.byte d b = ok d' ∧ Streaming d' := by
  by_cases hf : full d = true
  · exact ⟨d, byte_full d b hf, hd⟩
  · have hf : full d = false := by simpa using hf
    obtain ⟨data, out, hr⟩ := open_ready hd hf
    obtain ⟨d', hb, hend, hc, hresult⟩ := byte_spec data out d b hr
    refine ⟨d', hb, hc, fun hopen => ?_⟩
    rcases hresult with ⟨he, hfailed, hbits⟩ | ⟨_, hfailed, _⟩
    · exact ⟨he, data ++ [oct b], out ++ pend d', hbits⟩
    · simp [hfailed] at hopen

/-- Draining preserves the state needed by the next streaming call, including
the case where it releases the last pending symbol or the EOS report. -/
theorem next_streaming (d : huffman.Decode) (hd : Streaming d) :
    ∃ r d', huffman.Decode.Insts.Fictionet_coreSourceResultU8Error.next d = ok (r, d') ∧
      Streaming d' := by
  have hbound := hd.1
  obtain ⟨r, d', hn, hs, hf, _, h⟩ := next_spec d hbound
  refine ⟨r, d', hn, ?_⟩
  rcases h with ⟨_, _, hc, _, he⟩ | ⟨_, _, _, hc, he⟩ | ⟨_, _, _, rfl⟩
  · refine ⟨by omega, fun hopen => ?_⟩
    obtain ⟨he0, data, out, hh⟩ := hd.2 (hf ▸ hopen)
    exact ⟨he.trans he0, data, out, hs.symm ▸ hh⟩
  · refine ⟨by omega, fun hopen => ?_⟩
    obtain ⟨_, data, out, hh⟩ := hd.2 (hf ▸ hopen)
    exact ⟨he, data, out, hs.symm ▸ hh⟩
  · exact hd

/-- Finishing is total even before pending symbols are drained, after EOS,
or after an earlier finish. A refused finish leaves the same bounded state. -/
theorem end_streaming (d : huffman.Decode) (hd : Streaming d) :
    ∃ r d', huffman.Decode.end d = ok (r, d') ∧ Streaming d' := by
  unfold huffman.Decode.end
  by_cases hf : d.failed = true
  · exact ⟨.Err .Code, d, by simp [hf], hd⟩
  · have hf : d.failed = false := by simpa using hf
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : d.count != 0#u8
    · exact ⟨.Err .Padding, d, by simp [hc], hd⟩
    · simp only [hc, padded_spec, bind_ok]
      by_cases hp : Padded d.state.val
      · refine ⟨.Ok (), { d with ended := true }, by simp [hp, hf], ?_⟩
        exact hd
      · exact ⟨.Err .Padding, d, by simp [hp], hd⟩

theorem decoder_lawful : LawfulOn decoder full advance Streaming where
  full_eq d _ := full_spec d
  byte_eq d hd b := by
    obtain ⟨d', hb, _⟩ := byte_streaming d hd b
    have ha := byteMeaning_of_eq decoder d d' b hb
    simpa only [advance, ha] using hb
  run_eq d _ r _ := default_run_eq_byte full advance d r
  byte_inv d hd b := by
    obtain ⟨d', hb, hs⟩ := byte_streaming d hd b
    have ha := byteMeaning_of_eq decoder d d' b hb
    simpa only [advance, ha] using hs

/-- Totality and exact consumption of the public streaming call. The FIFO
law belongs to the input source; the decoder invariant comes from `new` and
its own byte and drain transitions. No validity restriction is put on bytes. -/
theorem step_spec {I : Type} (src : fictionet_core.Source I U8)
    (held : I → List U8) (valid : I → Prop) (hI : Fifo src held valid)
    (d : huffman.Decode) (hd : Streaming d) (now : fictionet_core.Time)
    (i : I) (hi : valid i) :
    ∃ tick d' i', huffman.Decode.Insts.Fictionet_coreSMU8.step src d now i =
        ok (tick, d', i') ∧ valid i' ∧ Streaming d' ∧
      CodecInputProofs.feed full advance d (held i) = (d', held i') := by
  obtain ⟨tick, d', i', hp, hv, hf⟩ :=
    pull_refines_on decoder src full advance held valid Streaming decoder_lawful hI d hd now i hi
  refine ⟨tick, d', i', hp, hv, ?_, hf⟩
  have hs := feed_inv full advance Streaming decoder_lawful.byte_inv d (held i) hd
  simpa only [hf] using hs

#print axioms decoder_lawful
#print axioms new_streaming
#print axioms next_streaming
#print axioms end_streaming
#print axioms step_spec

end HuffmanRefines
