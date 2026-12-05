module

public import HuffmanProofs.Lemmas.Decode

@[expose] public section

/-! # The decoder as the spec's codec

`decodeWith data` is a Huffman decoder built from the translated functions: a
`Decode` from `new` fed every octet of the data with `byte`, its symbols taken
with `next`, then `end`. The
driver only calls them, converts octets and stops at the first error; the
decoding is theirs. `decoder_correct` is the spec's `HuffmanDecoderCorrect`
for it: `decode_obligation` and `decodeError_obligation`, for every input.
-/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_huffman
open Fictionet.Spec.Huffman Fictionet.Spec.Huffman.Facts
open HuffmanProofs.Effect

namespace HuffmanRefines

/-- A spec octet as a translated octet. -/
def nativeByte (b : UInt8) : U8 := U8.ofNatCore b.toNat b.toNat_lt

theorem oct_nativeByte (b : UInt8) : oct (nativeByte b) = b := by
  show UInt8.ofNat b.toNat = b
  simp

/-- The Rust error as the spec's. -/
def errorOf : huffman.Error → HuffmanError
  | .Code => .eosSymbol
  | .PaddingTooLong => .paddingTooLong
  | .PaddingNotEos => .paddingNotEos

/-- `next` until it reports nothing, at most `k` times; `byte` leaves at most
two symbols and then possibly EOS, so three calls drain it. -/
noncomputable def drain : Nat → huffman.Decode → List UInt8 → Except HuffmanError (List UInt8 × huffman.Decode)
  | 0, d, acc => .ok (acc, d)
  | k + 1, d, acc =>
    match (huffman.Decode.Insts.Fictionet_codecMachineSourceResultU8Error.next d).match with
    | .ok (some (.Ok s), d') => drain k d' (acc ++ [oct s])
    | .ok (some (.Err e), _) => .error (errorOf e)
    | .ok (none, d') => .ok (acc, d')
    | _ => .ok (acc, d)

/-- Every octet through `byte`, each followed by `drain`. -/
noncomputable def feed : List UInt8 → huffman.Decode → List UInt8 → Except HuffmanError (List UInt8 × huffman.Decode)
  | [], d, acc => .ok (acc, d)
  | b :: bs, d, acc =>
    match (huffman.Decode.Insts.Fictionet_codecParseBytewise.byte d (nativeByte b)).match with
    | .ok d' =>
      match drain 3 d' acc with
      | .ok (acc', d'') => feed bs d'' acc'
      | .error e => .error e
    | _ => .ok (acc, d)

/-- Accumulate decoded octets last first. A drain never traverses the
output produced by previous input bytes. -/
noncomputable def drainReversed : Nat → huffman.Decode → List UInt8 → Except HuffmanError (List UInt8 × huffman.Decode)
  | 0, d, acc => .ok (acc, d)
  | k + 1, d, acc =>
    match (huffman.Decode.Insts.Fictionet_codecMachineSourceResultU8Error.next d).match with
    | .ok (some (.Ok s), d') => drainReversed k d' (oct s :: acc)
    | .ok (some (.Err e), _) => .error (errorOf e)
    | .ok (none, d') => .ok (acc, d')
    | _ => .ok (acc, d)

noncomputable def feedReversed : List UInt8 → huffman.Decode → List UInt8 → Except HuffmanError (List UInt8 × huffman.Decode)
  | [], d, acc => .ok (acc, d)
  | b :: bs, d, acc =>
    match (huffman.Decode.Insts.Fictionet_codecParseBytewise.byte d (nativeByte b)).match with
    | .ok d' =>
      match drainReversed 3 d' acc with
      | .ok (acc', d'') => feedReversed bs d'' acc'
      | .error e => .error e
    | _ => .ok (acc, d)

def orderedResult : Except HuffmanError (List UInt8 × huffman.Decode) →
    Except HuffmanError (List UInt8 × huffman.Decode)
  | .ok (out, d) => .ok (out.reverse, d)
  | .error e => .error e

theorem drainReversed_eq (fuel : Nat) (d : huffman.Decode) (acc : List UInt8) :
    orderedResult (drainReversed fuel d acc) = drain fuel d acc.reverse := by
  induction fuel generalizing d acc with
  | zero => rfl
  | succ fuel ih =>
      simp only [drainReversed, drain]
      split
      · rename_i symbol next step
        simpa only [List.reverse_cons] using ih next (oct symbol :: acc)
      · rfl
      · rfl
      · rfl

theorem feedReversed_eq (input : List UInt8) (d : huffman.Decode) (acc : List UInt8) :
    orderedResult (feedReversed input d acc) = feed input d acc.reverse := by
  induction input generalizing d acc with
  | nil => rfl
  | cons byte rest ih =>
      simp only [feedReversed, feed]
      split
      · rename_i next byteStep
        have drained := drainReversed_eq 3 next acc
        cases result : drainReversed 3 next acc with
        | error error =>
            simp only [result, orderedResult] at drained
            rw [← drained]
            rfl
        | ok pair =>
            simp only [result, orderedResult] at drained
            rw [← drained]
            exact ih pair.2 pair.1
      · rfl

/-- `new`, `feed`, then `end`. -/
noncomputable def decodeWith (data : List UInt8) : Except HuffmanError (List UInt8) :=
  match huffman.Decode.new.match with
  | .ok d0 =>
    match orderedResult (feedReversed data d0 []) with
    | .ok (out, d) =>
      match (huffman.Decode.end d).match with
      | .ok (.Ok (), _) => .ok out
      | .ok (.Err e, _) => .error (errorOf e)
      | _ => .ok out
    | .error e => .error e
  | _ => .ok []

/-- Outcome of draining a non-error decoder with enough fuel. -/
structure DrainOkOutcome (k : Nat) (d : huffman.Decode) (acc : List UInt8) where
  dec : huffman.Decode
  drainEq : drain k d acc = .ok (acc ++ pend d, dec)
  countZero : dec.count.val = 0
  noError : dec.error = false
  stateEq : dec.state = d.state
  failedEq : dec.failed = d.failed
  endedEq : dec.ended = d.ended

theorem drain_ok_outcome : ∀ (k : Nat) (d : huffman.Decode) (acc : List UInt8),
    d.count.val + 1 ≤ k → d.count.val ≤ 2 → d.error = false →
    Nonempty (DrainOkOutcome k d acc)
  | 0, _, _, hk, _, _ => by omega
  | k + 1, d, acc, hk, hc, he => by
    obtain ⟨r, d', hn, hstep⟩ := decode_next_effect d
    rcases hstep with hemit | herr | hnone
    · have hc' : d'.count.val + 1 = d.count.val := hemit.countStep
      obtain ⟨dr⟩ := drain_ok_outcome k d' (acc ++ [oct d.first]) (by omega) (by omega)
        (hemit.errorEq.trans he)
      have hp := pend_emit hc hemit
      have hr := hemit.resEq
      rw [hr] at hn
      exact ⟨{
        dec := dr.dec
        drainEq := by
          simp only [drain, hn, Result.match.ok, dr.drainEq, hp, List.append_assoc,
            List.singleton_append]
        countZero := dr.countZero
        noError := dr.noError
        stateEq := dr.stateEq.trans hemit.stateEq
        failedEq := dr.failedEq.trans hemit.failedEq
        endedEq := dr.endedEq.trans hemit.endedEq
      }⟩
    · have herrT := herr.errorTrue
      rw [he] at herrT
      exact absurd herrT (by decide)
    · have hr := hnone.resEq
      have hd' := hnone.stateUnchanged
      have h0 := hnone.countZero
      rw [hr, hd'] at hn
      exact ⟨{
        dec := d
        drainEq := by
          simp only [drain, hn, Result.match.ok, pend, h0, ↓reduceIte, List.append_nil]
        countZero := h0
        noError := he
        stateEq := rfl
        failedEq := rfl
        endedEq := rfl
      }⟩

theorem drain_error : ∀ (k : Nat) (d : huffman.Decode) (acc : List UInt8), d.count.val + 1 ≤ k →
    d.count.val ≤ 2 → d.error = true → drain k d acc = .error .eosSymbol
  | 0, _, _, hk, _, _ => by omega
  | k + 1, d, acc, hk, hc, he => by
    obtain ⟨r, d', hn, hstep⟩ := decode_next_effect d
    rcases hstep with hemit | herr | hnone
    · have hc' : d'.count.val + 1 = d.count.val := hemit.countStep
      rw [hemit.resEq] at hn
      simp only [drain, hn, Result.match.ok]
      exact drain_error k d' _ (by omega) (by omega) (hemit.errorEq.trans he)
    · rw [herr.resEq] at hn
      simp only [drain, hn, Result.match.ok, errorOf]
    · have hnoneF := hnone.errorFalse
      rw [he] at hnoneF
      exact absurd hnoneF (by decide)

/-- Witness that `octetsBits data` contains an EOS code after `out`. -/
structure EosInBits (data : List UInt8) where
  out : List UInt8
  rem : Bits
  more : Bits
  bitsEq : octetsBits data = huffBits out ++ (symBits eos ++ rem) ++ more

/-- What feeding octets to a ready decoder gives: a ready decoder, or EOS
among the bits. -/
theorem feed_spec : ∀ (bs data out : List UInt8) (d : huffman.Decode), Ready data out d →
    (∃ out' d', feed bs d out = .ok (out', d') ∧ Ready (data ++ bs) out' d') ∨
    (feed bs d out = .error .eosSymbol ∧
      ∃ out' r more, octetsBits (data ++ bs) = huffBits out' ++ (symBits eos ++ r) ++ more)
  | [], data, out, d, hd => Or.inl ⟨out, d, rfl, by simpa using hd⟩
  | b :: bs, data, out, d, hd => by
    obtain ⟨d', hb, hres⟩ := byte_spec data out d (nativeByte b) hd
    have hend := hres.1
    have hc := hres.2.1
    have hcases := hres.2.2
    rw [oct_nativeByte] at hcases
    rcases hcases with ⟨he, hf, hh⟩ | ⟨he, hf, hbits⟩
    · obtain ⟨dr⟩ := drain_ok_outcome 3 d' out (by omega) hc he
      have hr : Ready (data ++ [b]) (out ++ pend d') dr.dec :=
        Ready.ofFields dr.countZero dr.noError (dr.failedEq.trans hf) (dr.endedEq.trans hend)
          (dr.stateEq ▸ hh)
      rcases feed_spec bs (data ++ [b]) (out ++ pend d') dr.dec hr with
        ⟨o, e, hfe, hre⟩ | ⟨hfe, hrest⟩
      · refine Or.inl ⟨o, e, ?_, by simpa using hre⟩
        simp only [feed, hb, Result.match.ok, dr.drainEq, hfe]
      · obtain ⟨o, r, m, hbt⟩ := hrest
        refine Or.inr ⟨?_, ?_⟩
        · simp only [feed, hb, Result.match.ok, dr.drainEq, hfe]
        · exact ⟨o, r, m, by simpa using hbt⟩
    · obtain ⟨r, more, hbt⟩ := hbits
      refine Or.inr ⟨?_, ?_⟩
      · simp only [feed, hb, Result.match.ok, drain_error 3 d' out (by omega) hc he]
      · refine ⟨out ++ pend d', r, more ++ octetsBits bs, ?_⟩
        rw [show data ++ b :: bs = (data ++ [b]) ++ bs by simp, octetsBits_append, hbt]
        simp [List.append_assoc]

/-- Outcome of `decodeWith data`: either every octet decoded to a state, or EOS was found. -/
inductive DecodeWithOutcome (data : List UInt8) : Prop where
  | state (out : List UInt8) (s : Nat)
      (eq : decodeWith data = if Padded s then .ok out else .error (errorOf (padErr s)))
      (holds : Holds data out s)
  | eos (eq : decodeWith data = .error .eosSymbol) (trace : Nonempty (EosInBits data))

theorem decodeWith_outcome (data : List UInt8) : DecodeWithOutcome data := by
  obtain ⟨d0, hn, h0⟩ := new_spec
  rcases feed_spec data [] [] d0 h0 with ⟨out, d, hf, hr⟩ | ⟨hf, rest⟩
  · obtain ⟨d', he⟩ := end_spec _ _ d hr
    refine .state out d.state.val ?_ (by simpa using hr.holds)
    simp only [decodeWith, feedReversed_eq, List.reverse_nil, hn, Result.match.ok, hf, he]
    by_cases hp : Padded d.state.val <;> simp [hp, errorOf]
  · obtain ⟨out', r, more, hbits⟩ := rest
    refine .eos ?_ ⟨{ out := out', rem := r, more := more, bitsEq := by simpa using hbits }⟩
    simp only [decodeWith, feedReversed_eq, List.reverse_nil, hn, Result.match.ok, hf]

/-- What `decodeWith` gives, by cases. -/
theorem decodeWith_cases (data : List UInt8) :
    (∃ out s, decodeWith data = (if Padded s then .ok out else .error (errorOf (padErr s))) ∧
      Holds data out s) ∨
    (decodeWith data = .error .eosSymbol ∧
      ∃ out' r more, octetsBits data = huffBits out' ++ (symBits eos ++ r) ++ more) := by
  rcases decodeWith_outcome data with ⟨out, st, hd, hh⟩ | ⟨hd, ⟨tr⟩⟩
  · exact Or.inl ⟨out, st, hd, hh⟩
  · refine Or.inr ⟨hd, ?_⟩
    exact ⟨tr.out, tr.rem, tr.more, tr.bitsEq⟩

theorem decode_obligation (data s : List UInt8) :
    decodeWith data = .ok s ↔ HuffmanDecodesTo data s := by
  rcases decodeWith_outcome data with ⟨out, st, hd, hh⟩ | ⟨hd, ⟨tr⟩⟩
  · rw [hd]
    by_cases hp : Padded st
    · simp only [hp, ↓reduceIte, Except.ok.injEq]
      constructor
      · rintro rfl; exact holds_accept hh hp
      · intro ht; exact (holds_decodes hh ht).1
    · simp only [hp, ↓reduceIte, reduceCtorEq, false_iff]
      exact fun ht => hp (holds_decodes hh ht).2
  · rw [hd]
    simp only [reduceCtorEq, false_iff]
    exact eos_not_decodes tr.rem tr.more tr.bitsEq

theorem decodeError_obligation (data : List UInt8) (e : HuffmanError) :
    decodeWith data = .error e → HuffmanErrorApplies data e := by
  rcases decodeWith_outcome data with ⟨out, st, hd, hh⟩ | ⟨hd, ⟨tr⟩⟩
  · rw [hd]
    by_cases hp : Padded st
    · simp [hp]
    · simp only [hp, ↓reduceIte, Except.error.injEq]
      rintro rfl
      by_cases hl : st < 75
      · simpa [padErr, padErrVal, hl, errorOf] using holds_reject_short hh hp hl
      · simpa [padErr, padErrVal, hl, errorOf] using holds_reject_long hh (by omega)
  · rw [hd]
    simp only [Except.error.injEq]
    rintro rfl
    exact eos_applies tr.rem tr.more tr.bitsEq

/-- The translated decoder (`new`, every octet through `byte` and `next`, then
`end`) is a Huffman decoder as RFC 7541 Section 5.2 requires. -/
theorem decoder_correct : HuffmanDecoderCorrect decodeWith :=
  fun data => ⟨decode_obligation data, decodeError_obligation data⟩

#print axioms decode_obligation
#print axioms decodeError_obligation
#print axioms decoder_correct

end HuffmanRefines
