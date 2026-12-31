import Http1Engine.Effect.Http1.Shared
import Http1Engine.Effect.Http1.RetrySavedHead
import Http1BridgeEncoderState

open Aeneas Aeneas.Std Result fictionet_proto_http1 fictionet_engine_http1
open Http1Bridge.Encoder Http1Rfc.SendHead Http1Rfc.SendBody http1.encoder

set_option autoImplicit false

namespace Http1EnginePorts

variable {K H : Type} {L : Usize} (api : http1.send.Knowledge K)
  {e next : Encoder K L} {out buf : Slice U8}

theorem cancel_safe {writing} (safe : EncoderSafe e writing)
    (run : Encoder.cancel_pending api e = ok next) : EncoderSafe next := by
  rw [cancel_pending_spec, ok.injEq] at run
  subst next
  cases st : e.state <;> simp [EncoderSafe, st] at safe ⊢ <;> first | exact safe | exact safe.1

theorem content_safe {n r} (safe : EncoderSafe e)
    (run : Encoder.content api e n out = ok (r, next, buf)) : EncoderSafe next := by
  simp only [Encoder.content, lift, bind_ok] at run
  split at run
  · cases Result.ok_injective run; exact safe
  cases st : e.state <;> simp only [st] at run
  case Chunked =>
    obtain ⟨⟨opt, _⟩, _, run⟩ := bind_ok_iff.mp run; cases opt <;> cases Result.ok_injective run
    · exact safe
    · exact ⟨fun _ => safe.1 (.inl st), by simp⟩
  case Length =>
    split at run <;> cases Result.ok_injective run
    · exact safe
    · simp [EncoderSafe]
  all_goals cases Result.ok_injective run; first | exact safe | simp [EncoderSafe]

theorem content_end_safe {r} (safe : EncoderSafe e)
    (run : Encoder.content_end api e out = ok (r, next, buf)) : EncoderSafe next := by
  cases st : e.state <;> simp only [Encoder.content_end, st, lift, bind_ok] at run
  case Chunk =>
    obtain ⟨⟨opt, _⟩, _, run⟩ := bind_ok_iff.mp run; cases opt <;> cases Result.ok_injective run
    · exact safe
    · exact ⟨fun _ => safe.1 (.inr (.inl st)), by simp⟩
  all_goals cases Result.ok_injective run; exact safe

theorem last_safe {r} (safe : EncoderSafe e)
    (run : Encoder.last_chunk api e out = ok (r, next, buf)) : EncoderSafe next true := by
  by_cases st : e.state = .Chunked
  · simp only [Encoder.last_chunk, st, lift, bind_ok, uncurry_apply_pair, ↓reduceIte] at run
    split at run
    · cases Result.ok_injective run; exact ⟨fun _ => safe.1 (.inl st), by simp⟩
    obtain ⟨⟨opt, _⟩, _, run⟩ := bind_ok_iff.mp run; cases opt <;>
      cases Result.ok_injective run <;> exact ⟨fun _ => safe.1 (.inl st), by simp⟩
  · rw [last_chunk_eq_bad_state api e out st] at run
    cases Result.ok_injective run
    exact ⟨safe.1, fun _ => rfl⟩

theorem finish_safe {writing r} (safe : EncoderSafe e writing)
    (run : Encoder.finish api e out = ok (r, next, buf)) : EncoderSafe next writing := by
  unfold Encoder.finish at run
  split at run
  · cases Result.ok_injective run; exact safe
  cases st : e.state <;> simp only [st, lift, bind_ok, uncurry_apply_pair, ↓reduceIte,
    Bool.false_eq_true, Array.to_slice_mut] at run
  case Trailers =>
    have saved := safe.1 (.inr (.inr st))
    split at run
    · cases Result.ok_injective run; exact ⟨fun _ => saved, fun _ => safe.2 st⟩
    obtain ⟨⟨_, _⟩, _, run⟩ := bind_ok_iff.mp run
    simp only [uncurry_apply_pair] at run
    iterate 5 obtain ⟨_, _, run⟩ := bind_ok_iff.mp run
    split at run
    · obtain ⟨⟨opt, _⟩, _, run⟩ := bind_ok_iff.mp run; cases opt <;>
        cases Result.ok_injective run <;> exact ⟨fun _ => saved, fun _ => safe.2 st⟩
    · cases Result.ok_injective run; exact ⟨fun _ => saved, fun _ => safe.2 st⟩
  case Chunked =>
    obtain ⟨⟨opt, _⟩, _, run⟩ := bind_ok_iff.mp run; cases opt <;>
      cases Result.ok_injective run <;> exact ⟨fun _ => safe.1 (.inl st), by simp⟩
  case Chunk => cases Result.ok_injective run; exact ⟨fun _ => safe.1 (.inr (.inl st)), by simp⟩
  case Length => split at run <;> cases Result.ok_injective run <;> simp [EncoderSafe]
  all_goals cases Result.ok_injective run; simp [EncoderSafe]

theorem finished_safe {length}
    (run : Encoder.finish api e out = ok (.Ok length, next, buf)) : EncoderSafe next := by
  simp [EncoderSafe, (finish_ok_inv api run).2.1]

theorem field_frame {r nm v} (run : Encoder.field api e out nm v = ok (r, next, buf)) :
    next.state = e.state ∧ next.accepted = e.accepted ∧ next.head_names = e.head_names ∧
      next.limits = e.limits := by
  unfold Encoder.field at run
  obtain ⟨⟨state, trailer⟩, start, run⟩ := bind_ok_iff.mp run
  have eq : state = e.state := by
    cases st : e.state <;> rw [st] at start <;> cases Result.ok_injective start <;> rfl
  subst state
  simp only [uncurry_apply_pair, lift, bind_ok, refuse_eq] at run
  obtain ⟨_, _, run⟩ := bind_ok_iff.mp run
  split at run
  case isFalse => cases Result.ok_injective run; exact ⟨rfl, rfl, rfl, rfl⟩
  iterate 9 obtain ⟨_, _, run⟩ := bind_ok_iff.mp run
  split at run
  · cases Result.ok_injective run; exact ⟨rfl, rfl, rfl, rfl⟩
  split at run
  · cases Result.ok_injective run; exact ⟨rfl, rfl, rfl, rfl⟩
  iterate 3 (obtain ⟨⟨_, _⟩, _, run⟩ := bind_ok_iff.mp run; simp only [uncurry_apply_pair] at run)
  split at run
  · cases Result.ok_injective run; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨opt, _⟩, _, run⟩ := bind_ok_iff.mp run; cases opt
  · cases Result.ok_injective run; exact ⟨rfl, rfl, rfl, rfl⟩
  simp only [uncurry_apply_pair] at run
  split at run
  · cases Result.ok_injective run; exact ⟨rfl, rfl, rfl, rfl⟩
  iterate 2 obtain ⟨_, _, run⟩ := bind_ok_iff.mp run
  split at run
  · obtain ⟨_, _, run⟩ := bind_ok_iff.mp run
    simp only [Array.to_slice_mut, uncurry_apply_pair] at run
    obtain ⟨_, _, run⟩ := bind_ok_iff.mp run
    cases Result.ok_injective run; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases Result.ok_injective run; exact ⟨rfl, rfl, rfl, rfl⟩

theorem field_safe {writing r nm v} (safe : EncoderSafe e writing)
    (run : Encoder.field api e out nm v = ok (r, next, buf)) : EncoderSafe next writing := by
  obtain ⟨state, accepted, names, _⟩ := field_frame api run
  unfold EncoderSafe SavedHead
  rw [state, accepted, names]
  exact safe

def Started (e : Encoder K L) (out : Slice U8) : Prop := ∃ fs, Written e out fs

theorem Started.safe (started : Started e out) : EncoderSafe e := by
  obtain ⟨_, written⟩ := started
  simp [EncoderSafe, written.st]

theorem request_started {m t v u} (run : Encoder.request_line api e out m t v = ok (.Ok u, next, buf)) :
    Started next buf := by
  obtain ⟨st, count, fits, _⟩ := Http1Bridge.Encoder.request_line_ok_inv api run
  exact ⟨_, .empty st count fits⟩

theorem status_started {v s reason u}
    (run : Encoder.status_line api e out v s reason = ok (.Ok u, next, buf)) : Started next buf := by
  obtain ⟨st, count, fits, _⟩ := Http1Bridge.Encoder.status_line_ok_inv api run
  exact ⟨_, .empty st count fits⟩

theorem field_started {nm v u} (start : Started e out)
    (run : Encoder.field api e out nm v = ok (.Ok u, next, buf)) : Started next buf := by
  obtain ⟨_, written⟩ := start
  exact ⟨_, (written_field api written run).1⟩

/-- A message starts only when the encoder is idle. -/
theorem request_line_idle {m t v u}
    (run : Encoder.request_line api e out m t v = ok (.Ok u, next, buf)) : e.state = .Idle := by
  cases st : e.state <;> simp [Encoder.request_line, st, lift, sendable_spec, refuse_eq] at run
  rfl

theorem status_line_idle {v s reason u}
    (run : Encoder.status_line api e out v s reason = ok (.Ok u, next, buf)) : e.state = .Idle := by
  cases st : e.state <;> simp [Encoder.status_line, st, lift, sendable_spec, refuse_eq] at run
  rfl

theorem request_line_safe {m t v r} (safe : EncoderSafe e)
    (run : Encoder.request_line api e out m t v = ok (r, next, buf)) : EncoderSafe next := by
  cases r with
  | Ok u => exact (request_started api run).safe
  | Err err =>
    cases st : e.state <;> simp [Encoder.request_line, st, sendable_spec, lift, refuse_eq,
      eta_state e st] at run
    case Idle =>
      split at run
      · cases Result.ok_injective run; exact safe
      iterate 4 (obtain ⟨⟨_, _⟩, _, run⟩ := bind_ok_iff.mp run; simp at run)
      split at run
      · simp at run; obtain ⟨_, rfl, _⟩ := run; exact safe
      iterate 2 obtain ⟨_, _, run⟩ := bind_ok_iff.mp run
      split at run
      · obtain ⟨⟨opt, _⟩, _, run⟩ := bind_ok_iff.mp run
        cases opt <;> simp at run
        · obtain ⟨_, rfl, _⟩ := run; exact safe
        · obtain ⟨_, _, run⟩ := bind_ok_iff.mp run; simp at run
      · simp at run; obtain ⟨_, rfl, _⟩ := run; exact safe
    all_goals obtain ⟨_, rfl, _⟩ := run; exact safe

theorem status_line_safe {v s reason r} (safe : EncoderSafe e)
    (run : Encoder.status_line api e out v s reason = ok (r, next, buf)) : EncoderSafe next := by
  cases r with
  | Ok u => exact (status_started api run).safe
  | Err err =>
    cases st : e.state <;> simp [Encoder.status_line, st, sendable_spec, lift, refuse_eq,
      eta_state e st] at run
    case Idle =>
      split at run
      · cases Result.ok_injective run; exact safe
      iterate 5 obtain ⟨_, _, run⟩ := bind_ok_iff.mp run
      iterate 3 (obtain ⟨⟨_, _⟩, _, run⟩ := bind_ok_iff.mp run; simp at run)
      split at run
      · simp at run; obtain ⟨_, rfl, _⟩ := run; exact safe
      iterate 3 obtain ⟨_, _, run⟩ := bind_ok_iff.mp run
      split at run
      · simp at run; obtain ⟨_, rfl, _⟩ := run; exact safe
      obtain ⟨⟨opt, _⟩, _, run⟩ := bind_ok_iff.mp run
      cases opt <;> simp at run
      obtain ⟨_, rfl, _⟩ := run; exact safe
    all_goals obtain ⟨_, rfl, _⟩ := run; exact safe

variable (head : fields.Head H)

private theorem loop_keeps {P : Encoder K L → Prop} {W : Encoder K L → Slice U8 → Prop}
    (keep : ∀ {e next : Encoder K L} {out buf r nm v},
      Encoder.field api e out nm v = ok (r, next, buf) → P e → P next)
    (write : ∀ {e next : Encoder K L} {out buf u nm v},
      Encoder.field api e out nm v = ok (.Ok u, next, buf) → W e out → W next buf)
    {h good bytes count i} (held : P e)
    (run : rules.write_fields_loop head api e out h bytes count true i = ok (good, next, buf)) :
    P next ∧ (good = true → W e out → W next buf) := by
  generalize size : count.val - i.val = n
  induction n using Nat.strong_induction_on generalizing i e out with
  | h n ih =>
    rw [rules.write_fields_loop.eq_1] at run
    simp only [↓reduceIte] at run
    split at run
    · obtain ⟨field, _, run⟩ := bind_ok_iff.mp run
      have loop := bind_ok_iff.mp run
      refine loop.elim fun result stage => ?_
      obtain ⟨wrote, run⟩ := stage
      obtain ⟨mid, data, answer⟩ := result
      have step : ∃ nm v, Encoder.field api e out nm v = ok (answer, mid, data) := by
        cases field
        case' none => simp only [lift, bind_ok] at wrote
        case' some => iterate 2 obtain ⟨_, _, wrote⟩ := bind_ok_iff.mp wrote
        all_goals
          refine (bind_ok_iff.mp wrote).elim fun result step => ?_
          obtain ⟨read, eq⟩ := step
          obtain ⟨_, _, _⟩ := result
          cases Result.ok_injective eq
          exact ⟨_, _, read⟩
      obtain ⟨nm, v, step⟩ := step
      have kept := keep step held
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, checked, run⟩ := bind_ok_iff.mp run
      obtain ⟨j, inc, run⟩ := bind_ok_iff.mp run
      cases answer with
      | Err err =>
        simp [core.result.Result.is_ok] at checked
        subst_vars
        rw [rules.write_fields_loop.eq_1] at run
        simp at run
        obtain ⟨rfl, rfl, rfl⟩ := run
        exact ⟨kept, by simp⟩
      | Ok u =>
        simp [core.result.Result.is_ok] at checked
        subst_vars
        have moved := Http1EngineLengthBody.uadd_ok inc
        obtain ⟨after, start⟩ := ih (count.val - j.val) (by scalar_tac) (i := j) kept run rfl
        exact ⟨after, fun yes before => start yes (write step before)⟩
    · cases Result.ok_injective run
      exact ⟨held, fun _ start => start⟩

/-- What each field line keeps, the whole header section keeps. -/
theorem fields_keep {P : Encoder K L → Prop} {W : Encoder K L → Slice U8 → Prop}
    (keep : ∀ {e next : Encoder K L} {out buf r nm v},
      Encoder.field api e out nm v = ok (r, next, buf) → P e → P next)
    (write : ∀ {e next : Encoder K L} {out buf u nm v},
      Encoder.field api e out nm v = ok (.Ok u, next, buf) → W e out → W next buf)
    {h good} (held : P e) (run : rules.write_fields head api e out h = ok (good, next, buf)) :
    P next ∧ (good = true → W e out → W next buf) := by
  unfold rules.write_fields at run
  obtain ⟨_, _, run⟩ := bind_ok_iff.mp run
  obtain ⟨_, _, run⟩ := bind_ok_iff.mp run
  exact loop_keeps api head keep write held run

theorem fields_safe
    {writing h good} (safe : EncoderSafe e writing)
    (run : rules.write_fields head api e out h = ok (good, next, buf)) :
    EncoderSafe next writing ∧ (good = true → Started e out → Started next buf) :=
  fields_keep api head (fun run safe => field_safe api safe run)
    (fun run start => field_started api start run) safe run

end Http1EnginePorts
