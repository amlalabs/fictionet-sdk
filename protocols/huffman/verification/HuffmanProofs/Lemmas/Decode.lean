module

public import HuffmanProofs.Effect.Decode
public import HuffmanProofs.Lemmas.Table

@[expose] public section

/-! # The decoder's translated functions against the Appendix B invariant

One theorem per translated function of `Decode`: `row`, `emits`, `padded`,
`new`, `reset`, `full`, `byte`, `next` and `end`, proved from the effect
lemmas in `HuffmanProofs.Effect.Decode`.
`Holds data out s` (in `HuffmanFacts`) is the invariant: the bits of the coded
octets taken are the codes of the symbols decoded, then the bits of state `s`.
-/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_huffman
open Fictionet.Spec.Huffman Fictionet.Spec.Huffman.Facts
open HuffmanProofs.Effect

namespace HuffmanRefines

/-- A translated octet as a spec octet. -/
def oct (b : U8) : UInt8 := UInt8.ofNat b.val

theorem oct_toNat (b : U8) : (oct b).toNat = b.val := by
  simp only [oct]
  exact Nat.mod_eq_of_lt (by have := b.hmax; simp at this; omega)

theorem fail_eq : huffman.FAIL = 65535#u16 :=
  HuffmanProofs.Effect.fail_eq

theorem u8_lt (b : U8) : b.val < 256 := HuffmanProofs.Effect.u8_lt b
theorem u16_lt (b : U16) : b.val < 65536 := HuffmanProofs.Effect.u16_lt b
theorem cast_u8_of_u16 (r : U16) : (UScalar.cast .U8 r).val = r.val % 256 :=
  HuffmanProofs.Effect.cast_u8_of_u16 r
theorem numBits_ge : 32 ≤ System.Platform.numBits := HuffmanProofs.Effect.numBits_ge
theorem usize_big : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := HuffmanProofs.Effect.usize_big
theorem usize_size_big : 2 ^ 32 ≤ Usize.size := HuffmanProofs.Effect.usize_size_big
theorem cast_usize_of_u8 (r : U8) : (UScalar.cast .Usize r).val = r.val :=
  HuffmanProofs.Effect.cast_usize_of_u8 r
theorem cast_usize_of_u16 (r : U16) : (UScalar.cast .Usize r).val = r.val :=
  HuffmanProofs.Effect.cast_usize_of_u16 r
theorem getElem_getD {α : Type} (l : List α) (d : α) (i k : Nat) (hi : i < l.length) (h : i = k) :
    l[i] = l.getD k d := HuffmanProofs.Effect.getElem_getD l d i k hi h
theorem cast_u8_of_usize_small (r : Usize) (h : r.val < 256) : (UScalar.cast .U8 r).val = r.val :=
  HuffmanProofs.Effect.cast_u8_of_usize_small r h
theorem u8_eq_of_val {a b : U8} (h : a.val = b.val) : a = b :=
  HuffmanProofs.Effect.u8_eq_of_val h

/-! ## `row`, `emits`, `padded` -/

/-- `row state nibble` reads the row `HuffmanRefines.row` names. -/
theorem row_spec (st nib : U8) (hn : nib.val < 16) :
    ∃ r, huffman.row st nib = ok r ∧ r.val = row st.val nib.val :=
  row_effect st nib hn

/-- `emits r` is 1 exactly when the row's next state is below 15. -/
theorem emits_spec (r : U16) :
    ∃ e, huffman.emits r = ok e ∧ e.val = if r.val % 256 < 15 then 1 else 0 :=
  emits_effect r

/-- `padded state` decides `Padded`. -/
theorem padded_spec (st : U8) : huffman.padded st = ok (decide (Padded st.val)) :=
  padded_effect st

/-- The padding error `padding` reports for an unpadded state: longer than
seven bits from state 75 on, not EOS's bits below. -/
def padErr (s : Nat) : huffman.Error := padErrVal s

theorem padErr_cases (s : Nat) : padErr s = .PaddingNotEos ∨ padErr s = .PaddingTooLong := by
  unfold padErr padErrVal
  split <;> simp

/-- Two states with the same bits have the same padding error. -/
theorem padErr_of_pre {s t : Nat} (hs : s < 256) (ht : t < 256) (h : pre s = pre t) :
    padErr s = padErr t := by
  have hs' := pre_long s hs
  have ht' := pre_long t ht
  rw [h] at hs'
  unfold padErr padErrVal
  by_cases h1 : s < 75 <;> by_cases h2 : t < 75 <;> simp [h1, h2] <;> omega

/-- `padding state`: accepted exactly in a padded state, otherwise `padErr`. -/
theorem padding_state_spec (st : U8) :
    huffman.padding st = ok (if Padded st.val then .Ok () else .Err (padErr st.val)) :=
  padding_effect st

/-! ## The state -/

/-- The symbols held for `next`, in order. -/
def pend (d : huffman.Decode) : List UInt8 :=
  if d.count.val = 0 then [] else if d.count.val = 1 then [oct d.first] else [oct d.first, oct d.second]

/-- A decoder that holds nothing back, has seen no EOS and has not ended,
after taking the octets `data` and decoding the symbols `out`. -/
structure Ready (data out : List UInt8) (d : huffman.Decode) : Prop where
  countZero : d.count.val = 0
  noError : d.error = false
  notFailed : d.failed = false
  notEnded : d.ended = false
  holds : Holds data out d.state.val

theorem Ready.ofFields {data out : List UInt8} {d : huffman.Decode}
    (hc : d.count.val = 0) (he : d.error = false) (hf : d.failed = false)
    (hend : d.ended = false) (hh : Holds data out d.state.val) : Ready data out d :=
  { countZero := hc, noError := he, notFailed := hf, notEnded := hend, holds := hh }

theorem new_spec : ∃ d, huffman.Decode.new = ok d ∧ Ready [] [] d := by
  obtain ⟨d, hcall, hinit⟩ := decode_new_effect
  refine ⟨d, hcall, Ready.ofFields hinit.countZero hinit.noError hinit.notFailed hinit.notEnded ?_⟩
  rw [hinit.stateZero]
  exact holds_nil

theorem reset_spec (d : huffman.Decode) : huffman.Decode.reset d = huffman.Decode.new :=
  decode_reset_effect d

theorem full_spec (d : huffman.Decode) :
    huffman.Decode.Insts.Fictionet_codecParseBytewise.full d =
      ok (decide (d.count.val ≠ 0) || d.error || d.failed || d.ended) :=
  decode_full_effect d

/-! ## `byte` -/

/-- What one coded octet leaves: either a ready-to-drain decoder with the
symbols it completed held, or EOS among its bits. -/
def ByteResult (data out : List UInt8) (d' : huffman.Decode) : Prop :=
  d'.ended = false ∧ d'.count.val ≤ 2 ∧
    ((d'.error = false ∧ d'.failed = false ∧ Holds data (out ++ pend d') d'.state.val) ∨
     (d'.error = true ∧ d'.failed = true ∧
       ∃ r more, octetsBits data = huffBits (out ++ pend d') ++ (symBits eos ++ r) ++ more))

theorem byte_bits (data out : List UInt8) (b : U8) (st : Nat)
    (h : octetsBits data = huffBits out ++ pre st) :
    octetsBits (data ++ [oct b]) =
      huffBits out ++ pre st ++ bitsOf (b.val / 16) 4 ++ bitsOf (b.val % 16) 4 := by
  rw [octetsBits_append, h, octetsBits_cons, byteBits_nibbles, oct_toNat]
  simp [octetsBits, List.append_assoc]

theorem byte_spec (data out : List UInt8) (d : huffman.Decode) (b : U8) (hd : Ready data out d) :
    ∃ d', huffman.Decode.Insts.Fictionet_codecParseBytewise.byte d b = ok d' ∧
      ByteResult (data ++ [oct b]) out d' := by
  have hc := hd.countZero
  have he := hd.noError
  have hf := hd.notFailed
  have hend := hd.notEnded
  have hh := hd.holds
  have hst := hh.1
  have hbits := hh.2
  have hb := byte_bits data out b d.state.val hbits
  have hopen : decodeFull d = false := by
    simp [decodeFull, hc, he, hf, hend]
  have hbl := u8_lt b
  obtain ⟨d', hcall, hstep⟩ := decode_byte_open_effect d b hopen
  refine ⟨d', hcall, ?_⟩
  have hrow : ∀ s n, rowNat s n = row s n := fun _ _ => rfl
  rcases hstep with hhi | hlo | hok
  · have hrc : row d.state.val (b.val / 16) = 65535 := hhi.highFail
    obtain ⟨r, hre⟩ := nibble_eos out d.state.val (b.val / 16) hst (by omega) hrc
    have hcount0 : d'.count.val = 0 := by rw [hhi.countEq, hc]
    refine ⟨hhi.endedEq.trans hend, by omega, Or.inr ⟨hhi.errorTrue, hhi.failedTrue, ?_⟩⟩
    exists r, bitsOf (b.val % 16) 4
    simp only [pend, hcount0, ↓reduceIte, List.append_nil]
    rw [hb, List.append_assoc (huffBits out), hre]
  · have hhiNe : row d.state.val (b.val / 16) ≠ 65535 := hlo.highVal
    have hgo := nibble_go out d.state.val (b.val / 16) hst (by omega) hhiNe
    have hmidlt : row d.state.val (b.val / 16) % 256 < 256 := Nat.mod_lt _ (by decide)
    have hloFail : row (row d.state.val (b.val / 16) % 256) (b.val % 16) = 65535 := hlo.lowFail
    obtain ⟨r2, hre2⟩ := nibble_eos (out ++ emitted (row d.state.val (b.val / 16)))
      (row d.state.val (b.val / 16) % 256) (b.val % 16) hmidlt (by omega) hloFail
    have hpend : pend d' = emitted (row d.state.val (b.val / 16)) := by
      simp only [pend, emitted, hlo.countVal, oct, hlo.firstVal, hrow]
      by_cases h15 : row d.state.val (b.val / 16) % 256 < 15 <;> simp [h15]
    refine ⟨hlo.endedEq.trans hend, by rw [hlo.countVal]; split <;> omega,
      Or.inr ⟨hlo.errorTrue, hlo.failedTrue, ?_⟩⟩
    exists r2, []
    rw [hpend, hb, hgo, List.append_assoc (huffBits _), hre2, List.append_nil]
  · have hhiNe : row d.state.val (b.val / 16) ≠ 65535 := hok.highOk
    have hgo := nibble_go out d.state.val (b.val / 16) hst (by omega) hhiNe
    have hmidlt : row d.state.val (b.val / 16) % 256 < 256 := Nat.mod_lt _ (by decide)
    have hloNe : row (row d.state.val (b.val / 16) % 256) (b.val % 16) ≠ 65535 := hok.lowOk
    have hgo2 := nibble_go (out ++ emitted (row d.state.val (b.val / 16)))
      (row d.state.val (b.val / 16) % 256) (b.val % 16) hmidlt (by omega) hloNe
    have hpend : pend d' =
        emitted (row d.state.val (b.val / 16)) ++
          emitted (row (row d.state.val (b.val / 16) % 256) (b.val % 16)) := by
      by_cases h15 : row d.state.val (b.val / 16) % 256 < 15
      · have hf1 := hok.firstIfHigh h15
        have hs1 := hok.secondIfHigh h15
        simp only [pend, emitted, hok.countVal, hrow, h15, ↓reduceIte, oct, hf1, hs1]
        by_cases h15' : row (row d.state.val (b.val / 16) % 256) (b.val % 16) % 256 < 15 <;>
          simp [h15']
      · have hf1 := hok.firstIfNoHigh h15
        simp only [pend, emitted, hok.countVal, hrow, h15, ↓reduceIte, List.nil_append, oct, hf1]
        by_cases h15' : row (row d.state.val (b.val / 16) % 256) (b.val % 16) % 256 < 15 <;>
          simp [h15']
    refine ⟨hok.endedEq.trans hend, by rw [hok.countVal]; split <;> split <;> omega,
      Or.inl ⟨hok.errorEq.trans he, hok.failedEq.trans hf, ?_⟩⟩
    refine ⟨u8_lt d'.state, ?_⟩
    rw [hok.stateVal, hrow, hrow, hpend, hb, hgo, hgo2, List.append_assoc]

/-! ## `next` and `end` -/

theorem pend_emit {d d' : huffman.Decode} (hc : d.count.val ≤ 2) (h : NextEmit d r d') :
    pend d = oct d.first :: pend d' := by
  have h1 : d.count.val = 1 ∨ d.count.val = 2 := by
    have := h.countNz
    omega
  have hc' := h.countStep
  have hf := h.firstEq
  rcases h1 with h1 | h2
  · have h0 : d'.count.val = 0 := by omega
    simp [pend, h1, h0]
  · have h1' : d'.count.val = 1 := by omega
    simp [pend, h2, h1', hf]

theorem next_spec (d : huffman.Decode) (hc : d.count.val ≤ 2) :
    ∃ r d', huffman.Decode.Insts.Fictionet_codecMachineSourceResultU8Error.next d = ok (r, d') ∧
      d'.state = d.state ∧ d'.failed = d.failed ∧ d'.ended = d.ended ∧
      ((d.count.val ≠ 0 ∧ r = some (.Ok d.first) ∧ d'.count.val + 1 = d.count.val ∧
          pend d = oct d.first :: pend d' ∧ d'.error = d.error) ∨
        (d.count.val = 0 ∧ d.error = true ∧ r = some (.Err .Code) ∧ d'.count.val = 0 ∧
          d'.error = false) ∨
        (d.count.val = 0 ∧ d.error = false ∧ r = none ∧ d' = d)) := by
  obtain ⟨r, d', hcall, hstep⟩ := decode_next_effect d
  exists r, d'
  rcases hstep with hemit | herr | hnone
  · refine ⟨hcall, hemit.stateEq, hemit.failedEq, ?_⟩
    refine ⟨hemit.endedEq, Or.inl ?_⟩
    refine ⟨hemit.countNz, hemit.resEq, hemit.countStep, ?_⟩
    exact ⟨pend_emit hc hemit, hemit.errorEq⟩
  · refine ⟨hcall, herr.stateEq, herr.failedEq, ?_⟩
    refine ⟨herr.endedEq, ?_⟩
    right; left
    refine ⟨herr.countZero, herr.errorTrue, herr.resEq, ?_⟩
    exact ⟨herr.countAfter, herr.errorAfter⟩
  · refine ⟨hcall, ?_, ?_, ?_⟩
    · rw [hnone.stateUnchanged]
    · rw [hnone.stateUnchanged]
    · refine ⟨by rw [hnone.stateUnchanged], ?_⟩
      right; right
      exact ⟨hnone.countZero, hnone.errorFalse, hnone.resEq, hnone.stateUnchanged⟩

/-- A drain either stops, reports EOS, or removes one pending symbol. This
holds even for an arbitrary machine count, so a caller's drain-loop bound
does not assume a successfully validated header or a ready decoder. -/
theorem next_progress (d : huffman.Decode) :
    ∃ output after, huffman.Decode.Insts.Fictionet_codecMachineSourceResultU8Error.next d = ok (output, after) ∧
      ((output = some (.Ok d.first) ∧ after.count.val + 1 = d.count.val) ∨
        (output = some (.Err .Code) ∧ d.count.val = 0) ∨
        (output = none ∧ d.count.val = 0)) := by
  obtain ⟨output, after, hcall, hstep⟩ := decode_next_effect d
  refine ⟨output, after, hcall, ?_⟩
  rcases hstep with hemit | herr | hnone
  · left; exact ⟨hemit.resEq, hemit.countStep⟩
  · right; left; exact ⟨herr.resEq, herr.countZero⟩
  · right; right; exact ⟨hnone.resEq, hnone.countZero⟩

/-- `end` on a ready decoder accepts exactly in a padded state. -/
theorem end_spec (data out : List UInt8) (d : huffman.Decode) (hd : Ready data out d) :
    ∃ d', huffman.Decode.end d =
      ok (if Padded d.state.val then .Ok () else .Err (padErr d.state.val), d') := by
  have hf := hd.notFailed
  obtain ⟨r, d', hcall, hstep⟩ := decode_end_effect d
  cases hstep with
  | failed hfail _ _ => rw [hf] at hfail; cases hfail
  | ok _ hp hr _ =>
    refine ⟨d', ?_⟩
    rw [hcall, hr]
    have hp' : Padded d.state.val := hp
    simp [hp']
  | padErr _ hnp hr _ =>
    refine ⟨d', ?_⟩
    rw [hcall, hr]
    have hnp' : ¬ Padded d.state.val := hnp
    simp [padErr, hnp']

end HuffmanRefines
