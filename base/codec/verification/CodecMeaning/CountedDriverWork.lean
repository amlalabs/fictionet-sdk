import CodecMeaning.DriverWork
import FictionetCodecCounted.machine_Source

/-! # Connect the generic driver trace to the counted driver -/

open Aeneas Aeneas.Std Result Counted
open fictionet_codec
set_option autoImplicit false

namespace CodecMeaning.Work

private theorem counted_stop {P I : Type} (parser : parse.Bytewise P)
    (source : machine.Source I U8) (state : P) (input : I) (did : Bool) :
    fictionet_codec.Counted.parse.pull_loop parser source state input did false =
      ok ((state, input, did), 0) := by
  rw [fictionet_codec.Counted.parse.pull_loop]
  rfl

/-- Each round of the existing generic driver trace charges at most eight
    counted callback and control steps. The result is the same as the trace. -/
theorem pullRounds_counted {P I : Type} {parser : parse.Bytewise P} {source : machine.Source I U8}
    {state last : P} {input rest : I} {did going lastDid : Bool} {rounds : Nat}
    (trace : PullRounds parser source state input did going last rest lastDid rounds) :
    ∃ work, (fictionet_codec.Counted.parse.pull_loop parser source state input did going).run =
      ok ((last, rest, lastDid), work) ∧ work ≤ 8 * rounds := by
  induction trace with
  | stop state input did =>
    exact ⟨0, counted_stop parser source state input did, by omega⟩
  | full chunk full =>
    cases chunk with
    | empty exposed empty =>
      refine ⟨3, ?_, by omega⟩
      rw [fictionet_codec.Counted.parse.pull_loop]
      simp [Counted.C.run, Counted.C.bind, Counted.C.pure, Counted.tick, Counted.storage,
        Counted.costed, Counted.lift, exposed, core.slice.Slice.is_empty, Slice.length, empty,
        full, counted_stop, Std.bind_ok]
    | taken exposed nonempty parsed bounded skipped =>
      refine ⟨5, ?_, by omega⟩
      rw [fictionet_codec.Counted.parse.pull_loop]
      cases did <;> simp [Counted.C.run, Counted.C.bind, Counted.C.pure, Counted.tick,
        Counted.storage, Counted.costed, Counted.lift, exposed, core.slice.Slice.is_empty,
        Slice.length, nonempty, parsed, skipped, full, counted_stop, Std.bind_ok]
  | empty chunk notFull ended =>
    cases chunk with
    | empty exposed empty =>
      refine ⟨4, ?_, by omega⟩
      rw [fictionet_codec.Counted.parse.pull_loop]
      simp [Counted.C.run, Counted.C.bind, Counted.C.pure, Counted.tick, Counted.storage,
        Counted.costed, Counted.lift, exposed, core.slice.Slice.is_empty, Slice.length, empty,
        notFull, ended, counted_stop, Std.bind_ok]
    | taken exposed nonempty parsed bounded skipped =>
      refine ⟨6, ?_, by omega⟩
      rw [fictionet_codec.Counted.parse.pull_loop]
      cases did <;> simp [Counted.C.run, Counted.C.bind, Counted.C.pure, Counted.tick,
        Counted.storage, Counted.costed, Counted.lift, exposed, core.slice.Slice.is_empty,
        Slice.length, nonempty, parsed, skipped, notFull, ended, counted_stop, Std.bind_ok]
  | byte chunk notFull read parsed fullResult tail ih =>
    obtain ⟨work, run, cost⟩ := ih
    change fictionet_codec.Counted.parse.pull_loop _ _ _ _ _ _ = _ at run
    cases chunk with
    | empty exposed empty =>
      refine ⟨6 + work, ?_, by omega⟩
      rw [fictionet_codec.Counted.parse.pull_loop]
      simp [Counted.C.run, Counted.C.bind, Counted.C.pure, Counted.tick, Counted.storage,
        Counted.costed, Counted.lift, exposed, core.slice.Slice.is_empty, Slice.length, empty,
        notFull, read, parsed, fullResult, run, Std.bind_ok, Nat.add_assoc]
    | taken exposed nonempty parsedChunk bounded skipped =>
      refine ⟨8 + work, ?_, by omega⟩
      rw [fictionet_codec.Counted.parse.pull_loop]
      cases did <;> simp [Counted.C.run, Counted.C.bind, Counted.C.pure, Counted.tick,
        Counted.storage, Counted.costed, Counted.lift, exposed, core.slice.Slice.is_empty,
        Slice.length, nonempty, parsedChunk, skipped, notFull, read, parsed, fullResult,
        run, Std.bind_ok, Nat.add_assoc]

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
  change fictionet_codec.Counted.parse.pull_loop _ _ _ _ _ _ = _ at loopRun
  have initial := laws.full_eq state stateValid
  have run : fictionet_codec.Counted.parse.pull parser source state now input =
      ok ((if lastDid then some now else none, last, rest), 2 + work) := by
    unfold fictionet_codec.Counted.parse.pull
    cases lastDid <;> simp [Counted.C.bind, Counted.C.pure, Counted.tick, Counted.storage,
      Counted.costed, Counted.lift, initial, loopRun, bool_not, Std.bind_ok, Nat.add_assoc]
  intro result c hc
  change fictionet_codec.Counted.parse.pull parser source state now input = _ at hc
  rw [run] at hc
  simp only [ok.injEq, Prod.mk.injEq] at hc
  omega

end CodecMeaning.Work
