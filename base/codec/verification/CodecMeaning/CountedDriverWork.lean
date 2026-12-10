import CodecMeaning.DriverWork
import FictionetCodecCounted.machine_Source

/-! # Connect the generic driver trace to the counted driver -/

open Aeneas Aeneas.Std Result Counted
open fictionet_codec CodecInputProofs Library Wire
set_option autoImplicit false

namespace CodecMeaning.Work

private theorem counted_stop {P I : Type} (parser : parse.Bytewise P)
    (source : machine.Source I U8) (state : P) (input : I) (did : Bool) :
    fictionet_codec.Counted.parse.pull_loop parser source state input did false =
      Counted.C.pure (state, input, did) := by
  rw [fictionet_codec.Counted.parse.pull_loop]
  rfl

/-- Each round of the existing generic driver trace charges at most eight
    counted callback and control steps. The result is the same as the trace. -/
theorem pullRounds_counted {P I : Type} {parser : parse.Bytewise P} {source : machine.Source I U8}
    {state last : P} {input rest : I} {did going lastDid : Bool} {rounds : Nat}
    (trace : PullRounds parser source state input did going last rest lastDid rounds) :
    ∃ work, fictionet_codec.Counted.parse.pull_loop parser source state input did going =
      Counted.costed (ok (last, rest, lastDid)) work ∧ work ≤ 8 * rounds := by
  induction trace with
  | stop state input did =>
    refine ⟨0, ?_, by omega⟩
    rw [counted_stop]
    simp [Counted.C.pure, Counted.costed] <;> rfl
  | @full state next input rest did taken chunk full =>
    cases chunk with
    | empty exposed empty =>
      refine ⟨3, ?_, by omega⟩
      rw [fictionet_codec.Counted.parse.pull_loop]
      simp [Counted.C.bind, Counted.C.pure, Counted.tick, Counted.storage,
        Counted.costed, Counted.lift, exposed, core.slice.Slice.is_empty, Slice.length, empty,
        full, counted_stop, Std.bind_ok] <;> rfl
    | taken exposed nonempty parsed bounded skipped =>
      refine ⟨5, ?_, by omega⟩
      rw [fictionet_codec.Counted.parse.pull_loop]
      cases did <;> simp [Counted.C.bind, Counted.C.pure, Counted.tick,
        Counted.storage, Counted.costed, Counted.lift, exposed, core.slice.Slice.is_empty,
        Slice.length, nonempty, parsed, skipped, full, counted_stop, Std.bind_ok] <;> rfl
  | @empty state next input middle rest did taken chunk notFull ended =>
    cases chunk with
    | empty exposed empty =>
      refine ⟨4, ?_, by omega⟩
      rw [fictionet_codec.Counted.parse.pull_loop]
      simp [Counted.C.bind, Counted.C.pure, Counted.tick, Counted.storage,
        Counted.costed, Counted.lift, exposed, core.slice.Slice.is_empty, Slice.length, empty,
        notFull, ended, counted_stop, Std.bind_ok] <;> rfl
    | taken exposed nonempty parsed bounded skipped =>
      refine ⟨6, ?_, by omega⟩
      rw [fictionet_codec.Counted.parse.pull_loop]
      cases did <;> simp [Counted.C.bind, Counted.C.pure, Counted.tick,
        Counted.storage, Counted.costed, Counted.lift, exposed, core.slice.Slice.is_empty,
        Slice.length, nonempty, parsed, skipped, notFull, ended, counted_stop, Std.bind_ok] <;> rfl
  | @byte state middle next last input middleInput rest lastInput did taken full lastDid octet rounds chunk notFull read parsed fullResult tail ih =>
    obtain ⟨work, run, cost⟩ := ih
    cases chunk with
    | empty exposed empty =>
      refine ⟨6 + work, ?_, by omega⟩
      rw [fictionet_codec.Counted.parse.pull_loop]
      simp [Counted.C.bind, Counted.C.pure, Counted.tick, Counted.storage,
        Counted.costed, Counted.lift, exposed, core.slice.Slice.is_empty, Slice.length, empty,
        notFull, read, parsed, fullResult, run, Std.bind_ok] <;> simp only [← Nat.add_assoc] <;> rfl
    | taken exposed nonempty parsedChunk bounded skipped =>
      refine ⟨8 + work, ?_, by omega⟩
      rw [fictionet_codec.Counted.parse.pull_loop]
      cases did <;> simp [Counted.C.bind, Counted.C.pure, Counted.tick,
        Counted.storage, Counted.costed, Counted.lift, exposed, core.slice.Slice.is_empty,
        Slice.length, nonempty, parsedChunk, skipped, notFull, read, parsed, fullResult,
        run, Std.bind_ok] <;> simp only [← Nat.add_assoc] <;> rfl

/-- The counted driver inherits the existing FIFO and parser-law trace bound. -/
theorem pull_counted_work {P I : Type} (parser : parse.Bytewise P)
    (source : machine.Source I U8) (full : P → Bool) (byte : P → U8 → P)
    (inv : P → Prop) (laws : LawfulOn parser full byte inv)
    (held : I → List U8) (valid : I → Prop) (fifo : Fifo source held valid)
    (state : P) (input : I) (now : fictionet_core.Time)
    (stateValid : inv state) (inputValid : valid input) :
    Bounded (fictionet_codec.Counted.parse.pull parser source state now input)
      (2 + 8 * ((held input).length + 1)) := by
  obtain ⟨_, last, rest, lastDid, rounds, _, trace, _⟩ :=
    pull_work parser source full byte inv laws held valid fifo state input now stateValid inputValid
  have roundsBound := pullRounds_bound held valid fifo trace inputValid
  obtain ⟨work, loopRun, countedBound⟩ := pullRounds_counted trace
  have initial := laws.full_eq state stateValid
  have run : fictionet_codec.Counted.parse.pull parser source state now input =
      Counted.costed (ok (if lastDid then some now else none, last, rest)) (2 + work) := by
    unfold fictionet_codec.Counted.parse.pull
    cases lastDid <;> simp [Counted.C.bind, Counted.C.pure, Counted.tick, Counted.storage,
      Counted.costed, initial, loopRun, Std.bind_ok] <;> simp only [← Nat.add_assoc] <;> rfl
  rw [run]
  exact (Bounded.costed _ _).mono (by omega)

end CodecMeaning.Work
