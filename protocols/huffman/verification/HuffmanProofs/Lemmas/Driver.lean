module

public import HuffmanProofs.Lemmas.Decode
public import Driver

/-! The translated streaming entry point takes exactly the prefix described
by the byte decoder, over every ordered source and every input string. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_huffman
open CodecInputProofs
open Fictionet.Spec.Huffman.Facts
open HuffmanProofs.Effect

@[expose] public section

namespace HuffmanRefines

abbrev decoder := huffman.Decode.Insts.Fictionet_codecParseBytewise

def full (d : huffman.Decode) : Bool := decodeFull d

noncomputable def advance : huffman.Decode → U8 → huffman.Decode := byteMeaning decoder

/-- Construction and byte transitions establish a bit interpretation, retained
while symbols are drained. At most two symbols are held for the caller. -/
def Streaming (d : huffman.Decode) : Prop :=
  d.count.val ≤ 2 ∧ (d.failed = false →
    d.error = false ∧ ∃ data out, Holds data out d.state.val)

theorem ready_streaming {data out : List UInt8} {d : huffman.Decode}
    (h : Ready data out d) : Streaming d :=
  ⟨by have := h.countZero; omega, fun _ => ⟨h.noError, data, out, h.holds⟩⟩

theorem new_streaming : ∃ d, huffman.Decode.new = ok d ∧ Streaming d := by
  obtain ⟨d, hn, hr⟩ := new_spec
  exact ⟨d, hn, ready_streaming hr⟩

theorem reset_streaming (d : huffman.Decode) :
    ∃ d', huffman.Decode.reset d = ok d' ∧ Streaming d' := by
  rw [reset_spec]
  exact new_streaming

theorem open_ready {d : huffman.Decode} (hd : Streaming d) (h : full d = false) :
    ∃ data out, Ready data out d := by
  simp only [full, decodeFull, Bool.or_eq_false_iff, decide_eq_false_iff_not, ne_eq,
    Classical.not_not] at h
  obtain ⟨_, data, out, hh⟩ := hd.2 h.1.2
  exact ⟨data, out, Ready.ofFields h.1.1.1 h.1.1.2 h.1.2 h.2 hh⟩

theorem byte_full (d : huffman.Decode) (b : U8) (h : full d = true) :
    decoder.byte d b = ok d :=
  decode_byte_full_effect d b h

theorem byte_streaming (d : huffman.Decode) (hd : Streaming d) (b : U8) :
    ∃ d', decoder.byte d b = ok d' ∧ Streaming d' := by
  by_cases hf : full d = true
  · exact ⟨d, byte_full d b hf, hd⟩
  · have hf : full d = false := by simpa using hf
    obtain ⟨data, out, hr⟩ := open_ready hd hf
    obtain ⟨d', hb, hres⟩ := byte_spec data out d b hr
    refine ⟨d', hb, hres.2.1, fun hopen => ?_⟩
    rcases hres.2.2 with ⟨he, hfailed, hbits⟩ | ⟨_, hfailed, _⟩
    · exact ⟨he, data ++ [oct b], out ++ pend d', hbits⟩
    · simp [hfailed] at hopen

/-- Draining preserves the state needed by the next streaming call, including
the case where it releases the last pending symbol or the EOS report. -/
theorem next_streaming (d : huffman.Decode) (hd : Streaming d) :
    ∃ r d', huffman.Decode.symbol d = ok (r, d') ∧
      Streaming d' := by
  have hbound := hd.1
  obtain ⟨r, d', hn, hstep⟩ := decode_next_effect d
  refine ⟨r, d', hn, ?_⟩
  rcases hstep with hemit | herr | hnone
  · refine ⟨by have := hemit.countStep; omega, fun hopen => ?_⟩
    obtain ⟨he0, data, out, hh⟩ := hd.2 (hemit.failedEq ▸ hopen)
    exact ⟨hemit.errorEq.trans he0, data, out, hemit.stateEq.symm ▸ hh⟩
  · refine ⟨by have := herr.countAfter; omega, fun hopen => ?_⟩
    obtain ⟨_, data, out, hh⟩ := hd.2 (herr.failedEq ▸ hopen)
    exact ⟨herr.errorAfter, data, out, herr.stateEq.symm ▸ hh⟩
  · rw [hnone.stateUnchanged]
    exact hd

/-- Finishing is total even before pending symbols are drained, after EOS,
or after an earlier finish. A refused finish leaves the same bounded state;
an accepted one keeps the symbols not yet taken. -/
theorem end_streaming (d : huffman.Decode) (hd : Streaming d) :
    ∃ r d', huffman.Decode.end d = ok (r, d') ∧ Streaming d' := by
  obtain ⟨r, d', hcall, hstep⟩ := decode_end_effect d
  refine ⟨r, d', hcall, ?_⟩
  cases hstep with
  | failed _ _ hd' => rw [hd']; exact hd
  | ok _ _ _ hd' => rw [hd']; exact hd
  | padErr _ _ _ hd' => rw [hd']; exact hd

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
law belongs to the input piece; the decoder invariant comes from `new` and
its own byte and drain transitions. No validity restriction is put on bytes. -/
theorem feed_piece_spec {B : Type} (asRef : core.convert.AsRef B (Slice U8))
    (held : fictionet_core.piece.Piece B → List U8)
    (valid : fictionet_core.piece.Piece B → Prop) (hI : Fifo asRef held valid)
    (d : huffman.Decode) (hd : Streaming d)
    (i : fictionet_core.piece.Piece B) (hi : valid i) :
    ∃ did d' i', fictionet_codec.parse.Feed.Blanket.feed decoder asRef d i =
        ok (did, d', i') ∧ valid i' ∧ Streaming d' ∧
      CodecInputProofs.feed full advance d (held i) = (d', held i') := by
  obtain ⟨did, d', i', hfeed⟩ :=
    feed_refines_on decoder asRef full advance held valid Streaming decoder_lawful hI d hd i hi
  have hp := hfeed.1
  have hv := hfeed.2.1
  have hf := hfeed.2.2
  exists did, d', i'
  refine ⟨hp, hv, ?_, hf⟩
  have hs := feed_inv full advance Streaming decoder_lawful.byte_inv d (held i) hd
  simpa only [hf] using hs

#print axioms decoder_lawful
#print axioms new_streaming
#print axioms next_streaming
#print axioms end_streaming
#print axioms feed_piece_spec

end HuffmanRefines
