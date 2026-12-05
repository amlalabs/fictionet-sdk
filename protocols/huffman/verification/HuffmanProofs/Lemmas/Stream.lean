module

public import HuffmanProofs.Lemmas.DecodeCodec
public import HuffmanProofs.Lemmas.Driver

@[expose] public section

/-! # The streaming decoder meets `HuffmanDecoderCorrect`

`decoder_rfc` states RFC 7541 Section 5.2's decoder contract,
`HuffmanDecoderCorrect`, for the translated streaming decoder over octet
strings of every length: `Decode::new`, then for each octet `byte` and three
calls of `next`, then `end`. Its statement writes that driver out in full
(a `let` per piece) and names only translated functions, Lean's core and
`HuffmanProtoSpec`; it also states that no call fails. The lemmas below take
the pieces as arguments, with equations that the statement's pieces meet by
definition, and show that the driver gives `decodeWith`, for which
`decoder_correct` proves the contract. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_huffman
open Fictionet.Spec.Huffman Fictionet.Spec.Huffman.Facts

namespace HuffmanRefines

/-- The driver's state between octets: the symbols decoded so far and the
decoder, or the error that stopped it. -/
abbrev Fed := Except HuffmanError (List UInt8 × huffman.Decode)

/-- `take` applied `k + 1` times. -/
def takeN (take : Fed → Result Fed) : Nat → Fed → Result Fed
  | 0, x => take x
  | k + 1, x => do
    let y ← take x
    takeN take k y

/-- One `next` call after an octet: a symbol is appended, an error stops the
decoding, nothing leaves the symbols as they are. -/
def takeOk (out : List UInt8) (d : huffman.Decode) : Result Fed := do
  let (r, d) ← huffman.Decode.Insts.Fictionet_codecMachineSourceResultU8Error.next d
  match r with
  | none => ok (.ok (out, d))
  | some (.Ok s) => ok (.ok (out ++ [UInt8.ofNat s.val], d))
  | some (.Err e) => ok (.error (errorOf e))

theorem takeOk_none {out : List UInt8} {d d' : huffman.Decode}
    (h : huffman.Decode.Insts.Fictionet_codecMachineSourceResultU8Error.next d = ok (none, d')) :
    takeOk out d = ok (.ok (out, d')) := by
  rw [takeOk, h, bind_ok]
  rfl

theorem takeOk_sym {out : List UInt8} {d d' : huffman.Decode} {s : U8}
    (h : huffman.Decode.Insts.Fictionet_codecMachineSourceResultU8Error.next d = ok (some (.Ok s), d')) :
    takeOk out d = ok (.ok (out ++ [oct s], d')) := by
  rw [takeOk, h, bind_ok]
  rfl

theorem takeOk_err {out : List UInt8} {d d' : huffman.Decode} {e : huffman.Error}
    (h : huffman.Decode.Insts.Fictionet_codecMachineSourceResultU8Error.next d = ok (some (.Err e), d')) :
    takeOk out d = ok (.error (errorOf e)) := by
  rw [takeOk, h, bind_ok]
  rfl

/-- One octet: `byte`, then `take` three times. -/
def stepOk (take : Fed → Result Fed) (out : List UInt8) (d : huffman.Decode) (b : UInt8) :
    Result Fed := do
  let d ← huffman.Decode.Insts.Fictionet_codecParseBytewise.byte d (nativeByte b)
  let a ← take (.ok (out, d))
  let a ← take a
  take a

/-- `new`, the octets through `step`, then `end`. -/
def runBody (step : Fed → UInt8 → Result Fed) (data : List UInt8) :
    Result (Except HuffmanError (List UInt8)) := do
  let d ← huffman.Decode.new
  let fed ← data.foldlM step (.ok ([], d))
  match fed with
  | .error e => ok (.error e)
  | .ok (out, d) => do
    let (r, _) ← huffman.Decode.end d
    match r with
    | .Ok () => ok (.ok out)
    | .Err e => ok (.error (errorOf e))

section Pieces

variable (take : Fed → Result Fed)
  (htake_err : ∀ e, take (.error e) = ok (.error e))
  (htake_ok : ∀ out d, take (.ok (out, d)) = takeOk out d)

include htake_err in
theorem takeN_error (k : Nat) (e : HuffmanError) : takeN take k (.error e) = ok (.error e) := by
  induction k with
  | zero => exact htake_err e
  | succ k ih => simp only [takeN, htake_err, bind_ok, ih]

include htake_ok in
theorem takeN_none (k : Nat) (d : huffman.Decode) (acc : List UInt8)
    (hn : huffman.Decode.Insts.Fictionet_codecMachineSourceResultU8Error.next d = ok (none, d)) :
    takeN take k (.ok (acc, d)) = ok (.ok (acc, d)) := by
  induction k with
  | zero => simp only [takeN, htake_ok, takeOk_none hn]
  | succ k ih => simp only [takeN, htake_ok, takeOk_none hn, bind_ok, ih]

include htake_err htake_ok in
/-- `take` applied `k + 1` times to a streaming decoder is `drain (k + 1)`,
and leaves a streaming decoder. -/
theorem takeN_drain : ∀ (k : Nat) (d : huffman.Decode) (acc : List UInt8), Streaming d →
    takeN take k (.ok (acc, d)) = ok (drain (k + 1) d acc) ∧
      ∀ acc' d'', drain (k + 1) d acc = .ok (acc', d'') → Streaming d'' := by
  intro k
  induction k with
  | zero =>
    intro d acc hd
    obtain ⟨r, d', hn, -, -, -, h⟩ := next_spec d hd.1
    obtain ⟨r2, d2, hn2, hs2⟩ := next_streaming d hd
    rw [hn, ok.injEq, Prod.mk.injEq] at hn2
    obtain ⟨hr2, hd2⟩ := hn2
    rw [← hd2] at hs2
    rcases h with ⟨-, hr, -, -, -⟩ | ⟨-, -, hr, -, -⟩ | ⟨-, -, hr, hdd⟩
    · rw [hr] at hn
      refine ⟨?_, ?_⟩
      · simp only [takeN, htake_ok, takeOk_sym hn, hn, drain, Result.match.ok]
      · simp only [drain, hn, Result.match.ok, Except.ok.injEq, Prod.mk.injEq]
        rintro _ _ ⟨-, rfl⟩
        exact hs2
    · rw [hr] at hn
      refine ⟨?_, ?_⟩
      · simp only [takeN, htake_ok, takeOk_err hn, hn, drain, Result.match.ok]
      · simp only [drain, hn, Result.match.ok, reduceCtorEq, false_implies, implies_true]
    · rw [hr, hdd] at hn
      refine ⟨?_, ?_⟩
      · simp only [takeN, htake_ok, takeOk_none hn, hn, drain, Result.match.ok]
      · simp only [drain, hn, Result.match.ok, Except.ok.injEq, Prod.mk.injEq]
        rintro _ _ ⟨-, rfl⟩
        exact hd
  | succ k ih =>
    intro d acc hd
    obtain ⟨r, d', hn, -, -, -, h⟩ := next_spec d hd.1
    obtain ⟨r2, d2, hn2, hs2⟩ := next_streaming d hd
    rw [hn, ok.injEq, Prod.mk.injEq] at hn2
    obtain ⟨hr2, hd2⟩ := hn2
    rw [← hd2] at hs2
    rcases h with ⟨-, hr, -, -, -⟩ | ⟨-, -, hr, -, -⟩ | ⟨-, -, hr, hdd⟩
    · rw [hr] at hn
      obtain ⟨h1, h2⟩ := ih d' (acc ++ [oct d.first]) hs2
      have hd1 : drain (k + 1 + 1) d acc = drain (k + 1) d' (acc ++ [oct d.first]) := by
        rw [drain, hn, Result.match.ok]
      refine ⟨?_, by rw [hd1]; exact h2⟩
      rw [hd1, ← h1]
      simp only [takeN, htake_ok, takeOk_sym hn, bind_ok]
    · rw [hr] at hn
      refine ⟨?_, ?_⟩
      · simp only [takeN, htake_ok, takeOk_err hn, hn, bind_ok, drain, Result.match.ok,
          takeN_error take htake_err]
      · simp only [drain, hn, Result.match.ok, reduceCtorEq, false_implies, implies_true]
    · rw [hr, hdd] at hn
      refine ⟨?_, ?_⟩
      · simp only [takeN, htake_ok, takeOk_none hn, hn, bind_ok, drain, Result.match.ok,
          takeN_none take htake_ok k d acc hn]
      · simp only [drain, hn, Result.match.ok, Except.ok.injEq, Prod.mk.injEq]
        rintro _ _ ⟨-, rfl⟩
        exact hd

variable (step : Fed → UInt8 → Result Fed)
  (hstep_err : ∀ e b, step (.error e) b = ok (.error e))
  (hstep_ok : ∀ out d b, step (.ok (out, d)) b = stepOk take out d b)

include hstep_err in
theorem foldlM_error (bs : List UInt8) (e : HuffmanError) :
    bs.foldlM step (.error e) = ok (.error e) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.foldlM_cons, hstep_err, bind_tc_ok, ih]

include htake_err htake_ok hstep_err hstep_ok in
/-- Folding `step` over the octets from a streaming decoder is `feed`. -/
theorem foldlM_feed : ∀ (bs out : List UInt8) (d : huffman.Decode), Streaming d →
    bs.foldlM step (.ok (out, d)) = ok (feed bs d out)
  | [], _, _, _ => rfl
  | b :: bs, out, d, hd => by
    obtain ⟨d', hb, hs'⟩ := byte_streaming d hd (nativeByte b)
    have hb' : huffman.Decode.Insts.Fictionet_codecParseBytewise.byte d (nativeByte b) = ok d' := hb
    obtain ⟨h3, hs3⟩ := takeN_drain take htake_err htake_ok 2 d' out hs'
    have hstep : step (.ok (out, d)) b = ok (drain 3 d' out) := by
      rw [hstep_ok, stepOk, hb', bind_ok, ← h3]
      rfl
    rw [List.foldlM_cons, hstep, bind_tc_ok]
    cases hdr : drain 3 d' out with
    | error e =>
      rw [foldlM_error step hstep_err]
      simp only [feed, hb', Result.match.ok, hdr]
    | ok p =>
      obtain ⟨acc', d''⟩ := p
      rw [foldlM_feed bs acc' d'' (hs3 acc' d'' hdr)]
      simp only [feed, hb', Result.match.ok, hdr]

variable (run : List UInt8 → Result (Except HuffmanError (List UInt8)))
  (hrun : ∀ data, run data = runBody step data)

include htake_err htake_ok hstep_err hstep_ok hrun in
/-- The driver gives `decodeWith`, and never fails. -/
theorem run_decodeWith (data : List UInt8) : run data = ok (decodeWith data) := by
  obtain ⟨d0, hn, hs0⟩ := new_streaming
  rw [hrun, runBody, hn, bind_ok, foldlM_feed take htake_err htake_ok step hstep_err hstep_ok data [] d0 hs0,
    bind_ok]
  unfold decodeWith
  simp only [hn, Result.match.ok, feedReversed_eq, List.reverse_nil]
  cases hf : feed data d0 [] with
  | error e => rfl
  | ok p =>
    obtain ⟨out, d⟩ := p
    obtain ⟨r, d', he, -⟩ := end_streaming d (by
      -- `feed` from a streaming decoder ends at a streaming decoder.
      have key : ∀ (bs out : List UInt8) (d : huffman.Decode), Streaming d →
          ∀ out' d', feed bs d out = .ok (out', d') → Streaming d' := by
        intro bs
        induction bs with
        | nil =>
          intro out d hd out' d' h
          simp only [feed, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact hd
        | cons b bs ih =>
          intro out d hd out' d' h
          obtain ⟨d1, hb, hs1⟩ := byte_streaming d hd (nativeByte b)
          have hb' : huffman.Decode.Insts.Fictionet_codecParseBytewise.byte d (nativeByte b) =
            ok d1 := hb
          obtain ⟨-, hs3⟩ := takeN_drain take htake_err htake_ok 2 d1 out hs1
          simp only [feed, hb', Result.match.ok] at h
          cases hdr : drain 3 d1 out with
          | error e => rw [hdr] at h; cases h
          | ok q =>
            obtain ⟨acc', d''⟩ := q
            rw [hdr] at h
            exact ih acc' d'' (hs3 acc' d'' hdr) out' d' h
      exact key data [] d0 hs0 out d hf)
    simp only [he, bind_ok, Result.match.ok]
    rcases r with ⟨⟩ | e
    · rfl
    · rfl

end Pieces

/-- RFC 7541 Section 5.2, the decoder contract `HuffmanDecoderCorrect` for
octet strings of every length, met by the translated streaming decoder:
`Decode::new`, then for each octet `byte` followed by three calls of `next`
(an octet completes at most two symbols, and EOS is reported after them),
the symbols appended in order and the first error kept, then `end`. No call
fails, and the result is the string the data decodes to, or a Section 5.2
error that applies. -/
theorem decoder_rfc :
    let take : Except HuffmanError (List UInt8 × huffman.Decode) →
        Result (Except HuffmanError (List UInt8 × huffman.Decode)) := fun
      | .error e => ok (.error e)
      | .ok (out, d) => do
        let (r, d) ← huffman.Decode.Insts.Fictionet_codecMachineSourceResultU8Error.next d
        match r with
        | none => ok (.ok (out, d))
        | some (.Ok s) => ok (.ok (out ++ [UInt8.ofNat s.val], d))
        | some (.Err e) => ok (.error (match e with
          | .Code => .eosSymbol
          | .PaddingTooLong => .paddingTooLong
          | .PaddingNotEos => .paddingNotEos))
    let step : Except HuffmanError (List UInt8 × huffman.Decode) → UInt8 →
        Result (Except HuffmanError (List UInt8 × huffman.Decode)) := fun acc b =>
      match acc with
      | .error e => ok (.error e)
      | .ok (out, d) => do
        let d ← huffman.Decode.Insts.Fictionet_codecParseBytewise.byte d
          (U8.ofNatCore b.toNat b.toNat_lt)
        let a ← take (.ok (out, d))
        let a ← take a
        take a
    let run : List UInt8 → Result (Except HuffmanError (List UInt8)) := fun data => do
      let d ← huffman.Decode.new
      let fed ← data.foldlM step (.ok ([], d))
      match fed with
      | .error e => ok (.error e)
      | .ok (out, d) => do
        let (r, _) ← huffman.Decode.end d
        match r with
        | .Ok () => ok (.ok out)
        | .Err e => ok (.error (match e with
          | .Code => .eosSymbol
          | .PaddingTooLong => .paddingTooLong
          | .PaddingNotEos => .paddingNotEos))
    (∀ data, ∃ r, run data = ok r) ∧
      HuffmanDecoderCorrect fun data =>
        match (run data).match with
        | .ok r => r
        | _ => .error .eosSymbol := by
  intro take step run
  have hrun : ∀ data, run data = ok (decodeWith data) :=
    run_decodeWith take (fun _ => rfl) (fun _ _ => rfl) step (fun _ _ => rfl) (fun _ _ _ => rfl)
      run (fun _ => rfl)
  refine ⟨fun data => ⟨_, hrun data⟩, ?_⟩
  intro data
  simp only [hrun data, Result.match.ok]
  exact decoder_correct data

#print axioms decoder_rfc

end HuffmanRefines
