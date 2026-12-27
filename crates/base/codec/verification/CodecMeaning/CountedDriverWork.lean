import CodecMeaning.DriverWork
import FictionetCodecCounted.parse_Feed_Blanket_feed_loop

/-! # Connect the generic `feed` trace to the counted `feed` -/

open Aeneas Aeneas.Std Result Counted
open fictionet_codec CodecInputProofs Library Wire
set_option autoImplicit false

namespace CodecMeaning.Work

unseal C
attribute [local implicit_reducible] C

/-- A twin that erases to `f` and is bounded by `K` is `f`'s answer at some
cost of at most `K`. -/
private theorem twin_costed {α : Type} {f : Result α} {t : C α} {K : Nat}
    (e : Erases f t) (b : Bounded t K) {r : α} (h : f = ok r) :
    ∃ c, t = Counted.costed (ok r) c ∧ c ≤ K := by
  obtain ⟨c, hc⟩ := (e r).mp h
  exact ⟨c, by simpa [C.run, Counted.costed] using hc, b.run_le hc⟩

private theorem as_ref_costed {B : Type} (asRef : core.convert.AsRef B (Slice U8))
    (i : fictionet_core.piece.Piece B) {r : Slice U8}
    (h : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref asRef i = ok r) :
    ∃ c, fictionet_core.Counted.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref asRef i =
      Counted.costed (ok r) c ∧
      c ≤ fictionet_core.Counted.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref.cost :=
  twin_costed (fictionet_core.Counted.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref.erase asRef i)
    (fictionet_core.Counted.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref.bounded asRef i) h

private theorem skip_costed {B : Type} (asRef : core.convert.AsRef B (Slice U8))
    (i : fictionet_core.piece.Piece B) (n : Usize) {r : fictionet_core.piece.Piece B}
    (h : fictionet_core.piece.Piece.skip asRef i n = ok r) :
    ∃ c, fictionet_core.Counted.piece.Piece.skip asRef i n = Counted.costed (ok r) c ∧
      c ≤ fictionet_core.Counted.piece.Piece.skip.cost :=
  twin_costed (fictionet_core.Counted.piece.Piece.skip.erase asRef i n)
    (fictionet_core.Counted.piece.Piece.skip.bounded asRef i n) h

private theorem take_byte_costed {B : Type} (asRef : core.convert.AsRef B (Slice U8))
    (i : fictionet_core.piece.Piece B) {r : Option U8 × fictionet_core.piece.Piece B}
    (h : fictionet_core.piece.Piece.take_byte asRef i = ok r) :
    ∃ c, fictionet_core.Counted.piece.Piece.take_byte asRef i = Counted.costed (ok r) c ∧
      c ≤ fictionet_core.Counted.piece.Piece.take_byte.cost :=
  twin_costed (fictionet_core.Counted.piece.Piece.take_byte.erase asRef i)
    (fictionet_core.Counted.piece.Piece.take_byte.bounded asRef i) h

private theorem counted_stop {P B : Type} (parser : parse.Bytewise P)
    (asRef : core.convert.AsRef B (Slice U8)) (state : P) (input : fictionet_core.piece.Piece B)
    (did : Bool) :
    fictionet_codec.Counted.parse.Feed.Blanket.feed_loop parser asRef state input did false =
      Counted.C.pure (did, state, input) := by
  rw [fictionet_codec.Counted.parse.Feed.Blanket.feed_loop]
  rfl

/-- The most one round of the trace counts: the loop's own steps and the
callbacks, with `Piece`'s `as_ref`, `skip` and `take_byte` at their costs. -/
local notation "roundCost" =>
  (8 + fictionet_core.Counted.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref.cost +
    fictionet_core.Counted.piece.Piece.skip.cost + fictionet_core.Counted.piece.Piece.take_byte.cost)

/-- Each round of the generic `feed` trace charges at most `roundCost`
counted callback and control steps. The result is the same as the trace. -/
theorem feedRounds_counted {P B : Type} {parser : parse.Bytewise P}
    {source : core.convert.AsRef B (Slice U8)}
    {state last : P} {input rest : fictionet_core.piece.Piece B} {did going lastDid : Bool}
    {rounds : Nat}
    (trace : FeedRounds parser source state input did going last rest lastDid rounds) :
    ∃ work, fictionet_codec.Counted.parse.Feed.Blanket.feed_loop parser source state input did
        going = Counted.costed (ok (lastDid, last, rest)) work ∧ work ≤ roundCost * rounds := by
  induction trace with
  | stop state input did =>
    refine ⟨0, ?_, by omega⟩
    rw [counted_stop]
    simp [Counted.C.pure, Counted.costed]
  | @full state next input rest did taken chunk full =>
    cases chunk with
    | empty exposed empty =>
      obtain ⟨ca, hca, hcale⟩ := as_ref_costed source input exposed
      refine ⟨2 + ca, ?_, by omega⟩
      rw [fictionet_codec.Counted.parse.Feed.Blanket.feed_loop]
      simp [Counted.C.bind, Counted.C.pure, Counted.tick, Counted.storage,
        Counted.costed, Counted.lift, hca, core.slice.Slice.is_empty, Slice.length, empty,
        full, counted_stop, Std.bind_ok]
      all_goals (congr 2; omega)
    | taken exposed nonempty parsed bounded skipped =>
      obtain ⟨ca, hca, hcale⟩ := as_ref_costed source input exposed
      obtain ⟨cs, hcs, hcsle⟩ := skip_costed source input _ skipped
      refine ⟨3 + ca + cs, ?_, by omega⟩
      rw [fictionet_codec.Counted.parse.Feed.Blanket.feed_loop]
      cases did <;> simp [Counted.C.bind, Counted.C.pure, Counted.tick,
        Counted.storage, Counted.costed, Counted.lift, hca, core.slice.Slice.is_empty,
        Slice.length, nonempty, parsed, hcs, full, counted_stop, Std.bind_ok]
      all_goals (congr 2; omega)
  | @empty state next input middle rest did taken chunk notFull ended =>
    obtain ⟨ct, hct, hctle⟩ := take_byte_costed source middle ended
    cases chunk with
    | empty exposed empty =>
      obtain ⟨ca, hca, hcale⟩ := as_ref_costed source input exposed
      refine ⟨2 + ca + ct, ?_, by omega⟩
      rw [fictionet_codec.Counted.parse.Feed.Blanket.feed_loop]
      simp [Counted.C.bind, Counted.C.pure, Counted.tick, Counted.storage,
        Counted.costed, Counted.lift, hca, core.slice.Slice.is_empty, Slice.length, empty,
        notFull, hct, counted_stop, Std.bind_ok]
      all_goals (congr 2; omega)
    | taken exposed nonempty parsed bounded skipped =>
      obtain ⟨ca, hca, hcale⟩ := as_ref_costed source input exposed
      obtain ⟨cs, hcs, hcsle⟩ := skip_costed source input _ skipped
      refine ⟨3 + ca + cs + ct, ?_, by omega⟩
      rw [fictionet_codec.Counted.parse.Feed.Blanket.feed_loop]
      cases did <;> simp [Counted.C.bind, Counted.C.pure, Counted.tick,
        Counted.storage, Counted.costed, Counted.lift, hca, core.slice.Slice.is_empty,
        Slice.length, nonempty, parsed, hcs, notFull, hct, counted_stop, Std.bind_ok]
      all_goals (congr 2; omega)
  | @byte state middle next last input middleInput rest lastInput did taken full lastDid octet rounds chunk notFull read parsed fullResult tail ih =>
    obtain ⟨work, run, cost⟩ := ih
    obtain ⟨ct, hct, hctle⟩ := take_byte_costed source middleInput read
    cases chunk with
    | empty exposed empty =>
      obtain ⟨ca, hca, hcale⟩ := as_ref_costed source input exposed
      refine ⟨4 + ca + ct + work, ?_, by rw [Nat.mul_succ]; omega⟩
      rw [fictionet_codec.Counted.parse.Feed.Blanket.feed_loop]
      simp [Counted.C.bind, Counted.C.pure, Counted.tick, Counted.storage,
        Counted.costed, Counted.lift, hca, core.slice.Slice.is_empty, Slice.length, empty,
        notFull, hct, parsed, fullResult, run, Std.bind_ok]
      all_goals (congr 2; omega)
    | taken exposed nonempty parsedChunk bounded skipped =>
      obtain ⟨ca, hca, hcale⟩ := as_ref_costed source input exposed
      obtain ⟨cs, hcs, hcsle⟩ := skip_costed source input _ skipped
      refine ⟨5 + ca + cs + ct + work, ?_,
        by rw [Nat.mul_succ]; omega⟩
      rw [fictionet_codec.Counted.parse.Feed.Blanket.feed_loop]
      cases did <;> simp [Counted.C.bind, Counted.C.pure, Counted.tick,
        Counted.storage, Counted.costed, Counted.lift, hca, core.slice.Slice.is_empty,
        Slice.length, nonempty, parsedChunk, hcs, notFull, hct, parsed, fullResult,
        run, Std.bind_ok]
      all_goals (congr 2; omega)

/-- The counted `feed` inherits the `Piece` and parser-law trace bound. -/
theorem feed_counted_work {P B : Type} (parser : parse.Bytewise P)
    (source : core.convert.AsRef B (Slice U8)) (full : P → Bool) (byte : P → U8 → P)
    (inv : P → Prop) (laws : LawfulOn parser full byte inv)
    (held : fictionet_core.piece.Piece B → List U8) (valid : fictionet_core.piece.Piece B → Prop)
    (fifo : Fifo source held valid)
    (state : P) (input : fictionet_core.piece.Piece B)
    (stateValid : inv state) (inputValid : valid input) :
    Bounded (fictionet_codec.Counted.parse.Feed.Blanket.feed parser source state input)
      (2 + roundCost * ((held input).length + 1)) := by
  obtain ⟨last, rest, lastDid, rounds, _, trace, _⟩ :=
    feed_work parser source full byte inv laws held valid fifo state input stateValid inputValid
  have roundsBound := feedRounds_bound held valid fifo trace inputValid
  obtain ⟨work, loopRun, countedBound⟩ := feedRounds_counted trace
  have initial := laws.full_eq state stateValid
  have run : fictionet_codec.Counted.parse.Feed.Blanket.feed parser source state input =
      Counted.costed (ok (lastDid, last, rest)) (2 + work) := by
    unfold fictionet_codec.Counted.parse.Feed.Blanket.feed
    simp [Counted.C.bind, Counted.tick, Counted.storage,
      Counted.costed, initial, Std.bind_ok, loopRun]
    all_goals (congr 2; omega)
  rw [run]
  exact (Bounded.costed _ _).mono (by
    have := Nat.mul_le_mul_left roundCost roundsBound
    omega)

end CodecMeaning.Work
