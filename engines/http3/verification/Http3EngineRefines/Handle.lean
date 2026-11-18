import Http3EngineRefines.Live

/-! # `handle`: the spec's `Engine.submit`

`handle` is `prepare`, then `Output.reserve` on the charge, then `commit`.
Both sides, for every event of the Rust `Event` type:

* taken: the spec steps to a connection the new engine state is related to;
* refused: nothing changed, and the refusal is the spec's
  `Output.refusal`, either because the spec has no step for the event (or it
  is one of the gaps `RequestEnding` names) or because the spec's successor
  breaks the capacity bound (`Output.Bounded`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

def refusal : fictionet_engine_http3.Refusal → Output.Refusal
  | .Invalid => .invalid
  | .Busy => .busy
  | .Pending => .pending

theorem world_spec {ev : fictionet_engine_http3.Event} {e : Http3Engine.Event} (he : EventRel ev e) :
    fictionet_engine_http3.world ev = ok (Output.world e) := by
  cases ev <;> simp only [EventRel] at he <;> (first | subst he | obtain ⟨_, _, rfl⟩ := he) <;> rfl

theorem reserve_spec (s : Engine ROWS LOWER UPPER) (ch : fictionet_engine_http3.Charge) :
    ∃ b, Http3.reserve s ch = ok b ∧ (b = true ↔ Within ch (capacity s.config)) := by
  unfold Http3.reserve
  refine ⟨_, rfl, ?_⟩
  simp only [Within, capacity, Bool.and_eq_true, decide_eq_true_eq, u64_le, and_assoc]

/-- What `handle` did, on both sides. -/
def Handled {ROWS LOWER UPPER : Usize} (c : Http3Engine.Config) (s : Engine ROWS LOWER UPPER)
    (a : Http3Engine.Connection) (e : Http3Engine.Event) :
    core.result.Result Unit fictionet_engine_http3.Refusal × Engine ROWS LOWER UPPER → Prop
  | (.Ok _, s') => ∃ a', Http3Engine.Step c a e a' ∧ Rel c s' a'
  | (.Err r, s') => s' = s ∧
      (((¬ ∃ a', Http3Engine.Step c a e a') ∨ RequestEnding a e) ∧ refusal r = Output.refusal e none ∨
       (∃ a', Http3Engine.Step c a e a' ∧ ¬ Output.Bounded (capacity s.config) a') ∧
         ∀ plan, refusal r = Output.refusal e (some plan))

/-- `handle` against `Engine.submit`, for every event of the Rust type. -/
theorem handle_refines (h : Rel c s a) {ev : fictionet_engine_http3.Event} {e : Http3Engine.Event}
    (he : EventRel ev e) : ∃ out, Http3.handle s ev = ok out ∧ Handled c s a e out := by
  obtain ⟨o, ho, hp⟩ := prepare_prepared h he
  unfold Http3.handle
  rw [ho, bind_ok]
  cases o with
  | none =>
    simp only [world_spec he, bind_ok]
    cases hw : Output.world e
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨(.Err .Pending, s), rfl, rfl, Or.inl ⟨hp, by simp [refusal, Output.refusal, hw]⟩⟩
    · simp only [↓reduceIte]
      exact ⟨(.Err .Invalid, s), rfl, rfl, Or.inl ⟨hp, by simp [refusal, Output.refusal, hw]⟩⟩
  | some p =>
    obtain ⟨t, ch⟩ := p
    obtain ⟨a', st, charge, commit⟩ := hp
    obtain ⟨b, hb, hbi⟩ := reserve_spec s ch
    cases b
    · have hin : ¬ Within ch (capacity s.config) := fun w => by simpa using hbi.mpr w
      have unb : ¬ Output.Bounded (capacity s.config) a' := fun b => hin ((within_iff charge).mpr b)
      cases hw : Output.world e
      · exact ⟨(.Err .Pending, s), by simp [hb, world_spec he, hw], rfl, Or.inr ⟨⟨a', st, unb⟩,
          fun plan => by simp [refusal, Output.refusal, hw]⟩⟩
      · exact ⟨(.Err .Busy, s), by simp [hb, world_spec he, hw], rfl, Or.inr ⟨⟨a', st, unb⟩,
          fun plan => by simp [refusal, Output.refusal, hw]⟩⟩
    · obtain ⟨s', hs', rel⟩ := commit (hbi.mp rfl)
      exact ⟨(.Ok (), s'), by simp [hb, hs'], a', st, rel⟩

end Http3EngineRefines
