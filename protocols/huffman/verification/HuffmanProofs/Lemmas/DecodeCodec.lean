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

theorem drain_ok : ∀ (k : Nat) (d : huffman.Decode) (acc : List UInt8), d.count.val + 1 ≤ k →
    d.count.val ≤ 2 → d.error = false →
    ∃ d'', drain k d acc = .ok (acc ++ pend d, d'') ∧ d''.count.val = 0 ∧ d''.error = false ∧
      d''.state = d.state ∧ d''.failed = d.failed ∧ d''.ended = d.ended
  | 0, _, _, hk, _, _ => by omega
  | k + 1, d, acc, hk, hc, he => by
    obtain ⟨r, d', hn, hs, hf, hend, h⟩ := next_spec d hc
    rcases h with ⟨_, rfl, hc', hp, he'⟩ | ⟨_, he2, _⟩ | ⟨h0, _, rfl, hd'⟩
    · obtain ⟨d'', hd, h1, h2, h3, h4, h5⟩ :=
        drain_ok k d' (acc ++ [oct d.first]) (by omega) (by omega) (by rw [he', he])
      refine ⟨d'', ?_, h1, h2, h3.trans hs, h4.trans hf, h5.trans hend⟩
      simp only [drain, hn, Result.match.ok, hd, hp, List.append_assoc, List.singleton_append]
    · rw [he] at he2; cases he2
    · refine ⟨d, ?_, h0, he, rfl, rfl, rfl⟩
      simp only [drain, hn, Result.match.ok, hd', pend, h0, ↓reduceIte, List.append_nil]

theorem drain_error : ∀ (k : Nat) (d : huffman.Decode) (acc : List UInt8), d.count.val + 1 ≤ k →
    d.count.val ≤ 2 → d.error = true → drain k d acc = .error .eosSymbol
  | 0, _, _, hk, _, _ => by omega
  | k + 1, d, acc, hk, hc, he => by
    obtain ⟨r, d', hn, _, _, _, h⟩ := next_spec d hc
    rcases h with ⟨_, rfl, hc', _, he'⟩ | ⟨_, _, rfl, _⟩ | ⟨_, he2, _⟩
    · simp only [drain, hn, Result.match.ok]
      exact drain_error k d' _ (by omega) (by omega) (by rw [he', he])
    · simp only [drain, hn, Result.match.ok, errorOf]
    · rw [he] at he2; cases he2

/-- What feeding octets to a ready decoder gives: a ready decoder, or EOS
among the bits. -/
theorem feed_spec : ∀ (bs data out : List UInt8) (d : huffman.Decode), Ready data out d →
    (∃ out' d', feed bs d out = .ok (out', d') ∧ Ready (data ++ bs) out' d') ∨
    (feed bs d out = .error .eosSymbol ∧
      ∃ out' r more, octetsBits (data ++ bs) = huffBits out' ++ (symBits eos ++ r) ++ more)
  | [], data, out, d, hd => Or.inl ⟨out, d, rfl, by simpa using hd⟩
  | b :: bs, data, out, d, hd => by
    obtain ⟨d', hb, hend, hc, h⟩ := byte_spec data out d (nativeByte b) hd
    rw [oct_nativeByte] at h
    rcases h with ⟨he, hf, hh⟩ | ⟨he, hf, r, more, hbits⟩
    · obtain ⟨d'', hdr, h1, h2, h3, h4, h5⟩ := drain_ok 3 d' out (by omega) hc he
      have hr : Ready (data ++ [b]) (out ++ pend d') d'' :=
        ⟨h1, h2, h4.trans hf, h5.trans hend, h3 ▸ hh⟩
      rcases feed_spec bs (data ++ [b]) (out ++ pend d') d'' hr with ⟨o, e, hfe, hre⟩ | ⟨hfe, o, r, m, hbt⟩
      · refine Or.inl ⟨o, e, ?_, by simpa using hre⟩
        simp only [feed, hb, Result.match.ok, hdr, hfe]
      · refine Or.inr ⟨?_, o, r, m, by simpa using hbt⟩
        simp only [feed, hb, Result.match.ok, hdr, hfe]
    · refine Or.inr ⟨?_, out ++ pend d', r, more ++ octetsBits bs, ?_⟩
      · simp only [feed, hb, Result.match.ok, drain_error 3 d' out (by omega) hc he]
      · rw [show data ++ b :: bs = (data ++ [b]) ++ bs by simp, octetsBits_append, hbits]
        simp [List.append_assoc]

/-- What `decodeWith` gives, by cases. -/
theorem decodeWith_cases (data : List UInt8) :
    (∃ out s, decodeWith data = (if Padded s then .ok out else .error (errorOf (padErr s))) ∧
      Holds data out s) ∨
    (decodeWith data = .error .eosSymbol ∧
      ∃ out' r more, octetsBits data = huffBits out' ++ (symBits eos ++ r) ++ more) := by
  obtain ⟨d0, hn, h0⟩ := new_spec
  rcases feed_spec data [] [] d0 h0 with ⟨out, d, hf, hr⟩ | ⟨hf, rest⟩
  · obtain ⟨d', he⟩ := end_spec _ _ d hr
    refine Or.inl ⟨out, d.state.val, ?_, by simpa using hr.2.2.2.2⟩
    simp only [decodeWith, feedReversed_eq, List.reverse_nil, hn, Result.match.ok, hf, he]
    by_cases hp : Padded d.state.val <;> simp [hp, errorOf]
  · refine Or.inr ⟨?_, by simpa using rest⟩
    simp only [decodeWith, feedReversed_eq, List.reverse_nil, hn, Result.match.ok, hf]

theorem decode_obligation (data s : List UInt8) :
    decodeWith data = .ok s ↔ HuffmanDecodesTo data s := by
  rcases decodeWith_cases data with ⟨out, st, hd, hh⟩ | ⟨hd, out', r, more, hb⟩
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
    exact eos_not_decodes r more hb

theorem decodeError_obligation (data : List UInt8) (e : HuffmanError) :
    decodeWith data = .error e → HuffmanErrorApplies data e := by
  rcases decodeWith_cases data with ⟨out, st, hd, hh⟩ | ⟨hd, out', r, more, hb⟩
  · rw [hd]
    by_cases hp : Padded st
    · simp [hp]
    · simp only [hp, ↓reduceIte, Except.error.injEq]
      rintro rfl
      by_cases hl : st < 75
      · simpa [padErr, hl, errorOf] using holds_reject_short hh hp hl
      · simpa [padErr, hl, errorOf] using holds_reject_long hh (by omega)
  · rw [hd]
    simp only [Except.error.injEq]
    rintro rfl
    exact eos_applies r more hb

/-- The translated decoder (`new`, every octet through `byte` and `next`, then
`end`) is a Huffman decoder as RFC 7541 Section 5.2 requires. -/
theorem decoder_correct : HuffmanDecoderCorrect decodeWith :=
  fun data => ⟨decode_obligation data, decodeError_obligation data⟩

#print axioms decode_obligation
#print axioms decodeError_obligation
#print axioms decoder_correct

end HuffmanRefines
