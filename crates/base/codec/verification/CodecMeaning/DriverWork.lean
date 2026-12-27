module

public import CodecMeaning.Pull
import all FictionetCodec.Groups.parse_Feed_Blanket_feed_loop

@[expose] public section

set_option autoImplicit false

/-! Work of `feed` at its callback boundary. Each continuing round
consumes a byte through `Piece::take_byte`, even if the bulk parser consumed zero.
This bounds callback invocations and driver control; parser/source callback
internals have separate obligations. The premises below are the existing
semantic FIFO and parser laws, not assumptions about callback work.
-/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Library Wire

namespace CodecMeaning.Work

theorem bool_not (value : Bool) : decide (¬ value = true) = !value := by cases value <;> rfl

inductive Chunk {P B : Type} (parser : parse.Bytewise P) (source : core.convert.AsRef B (Slice U8)) :
    P → (fictionet_core.piece.Piece B) → P → (fictionet_core.piece.Piece B) → Bool → Prop where
  | empty {state : P} {input : (fictionet_core.piece.Piece B)} {ready : Slice U8}
      (exposed : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref source input = ok ready) (empty : ready.val = []) :
      Chunk parser source state input state input false
  | taken {state next : P} {input rest : (fictionet_core.piece.Piece B)} {ready : Slice U8} {count : Usize}
      (exposed : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref source input = ok ready) (nonempty : ready.val ≠ [])
      (parsed : parser.run state ready = ok (count, next))
      (bounded : count.val ≤ ready.val.length) (skipped : fictionet_core.piece.Piece.skip source input count = ok rest) :
      Chunk parser source state input next rest (count != 0#usize)

def afterChunk {P B : Type} (parser : parse.Bytewise P) (source : core.convert.AsRef B (Slice U8))
    (state : P) (input : (fictionet_core.piece.Piece B)) (did : Bool) : Result (Bool × P × (fictionet_core.piece.Piece B)) := do
  let full ← parser.full state
  if full then parse.Feed.Blanket.feed_loop parser source state input did false else
    let (next, rest) ← fictionet_core.piece.Piece.take_byte source input
    match next with
    | none => parse.Feed.Blanket.feed_loop parser source state rest did false
    | some byte =>
      let nextState ← parser.byte state byte
      let full ← parser.full nextState
      parse.Feed.Blanket.feed_loop parser source nextState rest true (¬ full)

theorem chunk_refines {P B : Type} {parser : parse.Bytewise P} {source : core.convert.AsRef B (Slice U8)}
    {state next : P} {input rest : (fictionet_core.piece.Piece B)} {taken : Bool} (trace : Chunk parser source state input next rest taken)
    (did : Bool) : parse.Feed.Blanket.feed_loop parser source state input did true =
      afterChunk parser source next rest (did || taken) := by
  cases trace with
  | empty exposed empty =>
    rw [parse.Feed.Blanket.feed_loop]
    simp [exposed, core.slice.Slice.is_empty, Slice.length, empty, afterChunk]; rfl
  | taken exposed nonempty parsed bounded skipped =>
    rw [parse.Feed.Blanket.feed_loop]
    cases did <;> simp [exposed, core.slice.Slice.is_empty, Slice.length, nonempty,
      parsed, skipped, afterChunk] <;> rfl

theorem chunk_keeps {P B : Type} {parser : parse.Bytewise P} {source : core.convert.AsRef B (Slice U8)}
    (held : (fictionet_core.piece.Piece B) → List U8) (valid : (fictionet_core.piece.Piece B) → Prop) (fifo : Fifo source held valid)
    {state next : P} {input rest : (fictionet_core.piece.Piece B)} {taken : Bool} (trace : Chunk parser source state input next rest taken)
    (inputValid : valid input) : valid rest ∧ (held rest).length ≤ (held input).length := by
  cases trace with
  | empty => exact ⟨inputValid, Nat.le_refl _⟩
  | taken exposed nonempty parsed bounded skipped =>
    obtain ⟨expected, call, good, remaining⟩ := fifo.skip_eq _ inputValid _ exposed _ bounded
    have same := Result.ok_injective (call.symm.trans skipped)
    cases same
    exact ⟨good, by rw [remaining, List.length_drop]; omega⟩

theorem next_consumes {B : Type} {source : core.convert.AsRef B (Slice U8)}
    (held : (fictionet_core.piece.Piece B) → List U8) (valid : (fictionet_core.piece.Piece B) → Prop) (fifo : Fifo source held valid)
    {input rest : (fictionet_core.piece.Piece B)} {byte : U8} (inputValid : valid input)
    (read : fictionet_core.piece.Piece.take_byte source input = ok (some byte, rest)) :
    valid rest ∧ (held rest).length + 1 = (held input).length := by
  have next := fifo.next_eq input inputValid
  cases contents : held input with
  | nil =>
    rw [contents] at next
    obtain ⟨expected, call, _, _⟩ := next
    have impossible := Result.ok_injective (call.symm.trans read)
    cases impossible
  | cons first tail =>
    rw [contents] at next
    obtain ⟨expected, call, good, remaining⟩ := next
    have same := Result.ok_injective (call.symm.trans read)
    have stateSame : expected = rest := congrArg Prod.snd same
    subst expected
    exact ⟨good, by rw [remaining]; simp⟩

inductive FeedRounds {P B : Type} (parser : parse.Bytewise P) (source : core.convert.AsRef B (Slice U8)) :
    P → (fictionet_core.piece.Piece B) → Bool → Bool → P → (fictionet_core.piece.Piece B) → Bool → Nat → Prop where
  | stop (state : P) (input : (fictionet_core.piece.Piece B)) (did : Bool) : FeedRounds parser source state input did false state input did 0
  | full {state next : P} {input rest : (fictionet_core.piece.Piece B)} {did taken : Bool}
      (chunk : Chunk parser source state input next rest taken) (full : parser.full next = ok true) :
      FeedRounds parser source state input did true next rest (did || taken) 1
  | empty {state next : P} {input middle rest : (fictionet_core.piece.Piece B)} {did taken : Bool}
      (chunk : Chunk parser source state input next middle taken) (notFull : parser.full next = ok false)
      (ended : fictionet_core.piece.Piece.take_byte source middle = ok (none, rest)) :
      FeedRounds parser source state input did true next rest (did || taken) 1
  | byte {state middle next last : P} {input middleInput rest lastInput : (fictionet_core.piece.Piece B)}
      {did taken full lastDid : Bool} {byte : U8} {cost : Nat}
      (chunk : Chunk parser source state input middle middleInput taken)
      (notFull : parser.full middle = ok false) (read : fictionet_core.piece.Piece.take_byte source middleInput = ok (some byte, rest))
      (parsed : parser.byte middle byte = ok next) (fullResult : parser.full next = ok full)
      (tail : FeedRounds parser source next rest true (!full) last lastInput lastDid cost) :
      FeedRounds parser source state input did true last lastInput lastDid (cost + 1)

theorem feedRounds_refines {P B : Type} {parser : parse.Bytewise P} {source : core.convert.AsRef B (Slice U8)}
    {state last : P} {input rest : (fictionet_core.piece.Piece B)} {did going lastDid : Bool} {cost : Nat}
    (trace : FeedRounds parser source state input did going last rest lastDid cost) :
    parse.Feed.Blanket.feed_loop parser source state input did going = ok (lastDid, last, rest) := by
  induction trace with
  | stop => exact feed_loop_stop _ _ _ _ _
  | full chunk full => rw [chunk_refines chunk]; simp [afterChunk, full, feed_loop_stop]
  | empty chunk notFull ended => rw [chunk_refines chunk]; simp [afterChunk, notFull, ended, feed_loop_stop]
  | byte chunk notFull read parsed fullResult tail ih =>
    rw [chunk_refines chunk]
    simp only [afterChunk, notFull, bind_ok, Bool.false_eq_true, ↓reduceIte, read, bool_not]
    change (do
      let nextState ← parser.byte _ _
      let isFull ← parser.full nextState
      parse.Feed.Blanket.feed_loop parser source nextState _ true (!isFull)) = _
    rw [parsed]
    simp only [bind_tc_ok]
    rw [fullResult]
    simp only [bind_tc_ok]
    exact ih

theorem feedRounds_bound {P B : Type} {parser : parse.Bytewise P} {source : core.convert.AsRef B (Slice U8)}
    (held : (fictionet_core.piece.Piece B) → List U8) (valid : (fictionet_core.piece.Piece B) → Prop) (fifo : Fifo source held valid)
    {state last : P} {input rest : (fictionet_core.piece.Piece B)} {did going lastDid : Bool} {cost : Nat}
    (trace : FeedRounds parser source state input did going last rest lastDid cost)
    (inputValid : valid input) : cost ≤ (held input).length + 1 := by
  induction trace with
  | stop => omega
  | full => omega
  | empty => omega
  | byte chunk notFull read parsed fullResult tail ih =>
    have middle := chunk_keeps held valid fifo chunk inputValid
    have remaining := next_consumes held valid fifo middle.1 read
    have tailBound := ih remaining.1
    omega

theorem chunk_exists {P B : Type} (parser : parse.Bytewise P) (source : core.convert.AsRef B (Slice U8))
    (full : P → Bool) (byte : P → U8 → P) (inv : P → Prop) (laws : LawfulOn parser full byte inv)
    (held : (fictionet_core.piece.Piece B) → List U8) (valid : (fictionet_core.piece.Piece B) → Prop) (fifo : Fifo source held valid)
    (state : P) (input : (fictionet_core.piece.Piece B)) (stateValid : inv state) (inputValid : valid input) (stateOpen : full state = false) :
    ∃ next rest taken, Chunk parser source state input next rest taken ∧ inv next ∧ valid rest ∧
      (held rest).length ≤ (held input).length := by
  obtain ⟨ready, exposed, _prefix⟩ := fifo.ready_eq input inputValid
  by_cases empty : ready.val = []
  · exact ⟨state, input, false, .empty exposed empty, stateValid, inputValid, Nat.le_refl _⟩
  · obtain ⟨count, next, parsed, bounded, meaning⟩ := laws.run_eq state stateValid ready stateOpen
    obtain ⟨rest, skipped, restValid, remaining⟩ := fifo.skip_eq input inputValid ready exposed count bounded
    have nextValid := feed_inv full byte inv laws.byte_inv state (ready.val.take count.val) stateValid
    rw [meaning] at nextValid
    exact ⟨next, rest, _, .taken exposed empty parsed bounded skipped, nextValid, restValid,
      by rw [remaining, List.length_drop]; omega⟩

theorem feedRounds_exists {P B : Type} (parser : parse.Bytewise P) (source : core.convert.AsRef B (Slice U8))
    (full : P → Bool) (byte : P → U8 → P) (inv : P → Prop) (laws : LawfulOn parser full byte inv)
    (held : (fictionet_core.piece.Piece B) → List U8) (valid : (fictionet_core.piece.Piece B) → Prop) (fifo : Fifo source held valid)
    (state : P) (input : (fictionet_core.piece.Piece B)) (did going : Bool) (stateValid : inv state) (inputValid : valid input)
    (enabled : going = !full state) :
    ∃ last rest lastDid cost, FeedRounds parser source state input did going last rest lastDid cost := by
  generalize size : (held input).length = remaining
  induction remaining using Nat.strongRecOn generalizing state input did going with
  | ind remaining ih =>
    cases going with
    | false => exact ⟨state, input, did, 0, .stop _ _ _⟩
    | true =>
      have stateOpen : full state = false := by simpa using enabled.symm
      obtain ⟨middle, middleInput, taken, chunk, middleValid, middleInputValid, shorter⟩ :=
        chunk_exists parser source full byte inv laws held valid fifo state input stateValid inputValid stateOpen
      by_cases stopped : full middle = true
      · exact ⟨middle, middleInput, did || taken, 1, .full chunk (by rw [laws.full_eq _ middleValid, stopped])⟩
      · have middleOpen : full middle = false := by simpa using stopped
        have next := fifo.next_eq middleInput middleInputValid
        cases contents : held middleInput with
        | nil =>
          rw [contents] at next
          obtain ⟨rest, ended, _, _⟩ := next
          exact ⟨middle, rest, did || taken, 1, .empty chunk (by rw [laws.full_eq _ middleValid, middleOpen]) ended⟩
        | cons first tail =>
          rw [contents] at next
          obtain ⟨rest, read, restValid, restHeld⟩ := next
          have nextValid := laws.byte_inv middle middleValid first
          have decreases : (held rest).length < remaining := by
            rw [restHeld]
            rw [contents, List.length_cons] at shorter
            omega
          obtain ⟨last, lastInput, lastDid, cost, tailTrace⟩ :=
            ih (held rest).length decreases (byte middle first) rest true (!full (byte middle first))
              nextValid restValid rfl rfl
          exact ⟨last, lastInput, lastDid, cost + 1, .byte chunk
            (by rw [laws.full_eq _ middleValid, middleOpen]) read (laws.byte_eq _ middleValid first)
            (laws.full_eq _ nextValid) tailTrace⟩

/-- A translated `feed` has a complete callback trace with at most 32
callback/control units per input byte plus one final round and initial full
test. Arbitrary parser callback internals are not given this bound. -/
theorem feed_work {P B : Type} (parser : parse.Bytewise P) (source : core.convert.AsRef B (Slice U8))
    (full : P → Bool) (byte : P → U8 → P) (inv : P → Prop) (laws : LawfulOn parser full byte inv)
    (held : (fictionet_core.piece.Piece B) → List U8) (valid : (fictionet_core.piece.Piece B) → Prop)
    (fifo : Fifo source held valid)
    (state : P) (input : (fictionet_core.piece.Piece B)) (stateValid : inv state) (inputValid : valid input) :
    ∃ last rest lastDid rounds, parse.Feed.Blanket.feed parser source state input = ok (lastDid, last, rest) ∧
      FeedRounds parser source state input false (!full state) last rest lastDid rounds ∧
      32 * rounds + 1 ≤ 32 * ((held input).length + 1) + 1 := by
  obtain ⟨last, rest, lastDid, rounds, trace⟩ := feedRounds_exists parser source full byte inv laws
    held valid fifo state input false (!full state) stateValid inputValid rfl
  have translated := feedRounds_refines trace
  have bound := feedRounds_bound held valid fifo trace inputValid
  refine ⟨last, rest, lastDid, rounds, ?_, trace, ?_⟩
  · simp only [parse.Feed.Blanket.feed, laws.full_eq _ stateValid, bind_ok]
    simpa [bool_not] using translated
  · omega

#print axioms feedRounds_bound
#print axioms feed_work

end CodecMeaning.Work
