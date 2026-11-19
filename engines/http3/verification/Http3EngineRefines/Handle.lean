import Http3EngineRefines.Live

/-! # `handle`: the spec's `Engine.submit`

`handle` is `prepare`, then `Output.reserve` on the charge, then `commit`.
Both sides, for every Rust event that names a spec event (`EventRel`; every
Rust event but a `Frame` whose values name no spec frame, which
`handle_unfit` and `handle_frame` cover):

* taken: the spec steps to a connection the new engine state is related to;
* refused: nothing changed, and the refusal is the spec's
  `Output.refusal`, either because the spec has no step for the event or
  because the spec's successor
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
  cases ev <;> simp only [EventRel] at he <;> (first | subst he | obtain ⟨_, _, rfl⟩ := he | obtain ⟨_, _, _, _, rfl⟩ := he) <;> rfl

theorem reserve_spec (s : Engine ROWS LOWER UPPER) (ch : fictionet_engine_http3.Charge) :
    ∃ b, Http3.reserve s ch = ok b ∧ (b = true ↔ Within ch (capacity s.config)) := by
  unfold Http3.reserve
  refine ⟨_, rfl, ?_⟩
  simp only [Within, capacity, Bool.and_eq_true, decide_eq_true_eq, u64_le, and_assoc]

/-- What `handle` did, on both sides. -/
def Handled {ROWS LOWER UPPER : Usize} (c : Http3Engine.Config) (s : Engine ROWS LOWER UPPER)
    (a : Http3Engine.Connection) (e : Http3Engine.Event) :
    core.result.Result Unit fictionet_engine_http3.Refusal × Engine ROWS LOWER UPPER → Prop
  | (.Ok _, s') => s'.config = s.config ∧ ∃ a', Http3Engine.Step c a e a' ∧ Rel c s' a'
  | (.Err r, s') => s' = s ∧
      ((¬ ∃ a', Http3Engine.Step c a e a') ∧ refusal r = Output.refusal e none ∨
       (∃ a', Http3Engine.Step c a e a' ∧ ¬ Output.Bounded (capacity s.config) a') ∧
         ∀ plan, refusal r = Output.refusal e (some plan))

/-- `handle` against `Engine.submit`, for every Rust event that names a
spec event. -/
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
    · obtain ⟨s', hs', hcfg, rel⟩ := commit (hbi.mp rfl)
      exact ⟨(.Ok (), s'), by simp [hb, hs'], hcfg, a', st, rel⟩

/-- `handle` never changes the configuration, taken or refused. -/
theorem handle_config (h : Rel c s a) {ev : fictionet_engine_http3.Event} {e : Http3Engine.Event}
    (he : EventRel ev e) {r : core.result.Result Unit fictionet_engine_http3.Refusal}
    {s' : Engine ROWS LOWER UPPER} (taken : Http3.handle s ev = ok (r, s')) : s'.config = s.config := by
  obtain ⟨out, ho, hd⟩ := handle_refines h he
  rw [taken] at ho
  simp only [ok.injEq] at ho
  subst ho
  cases r with
  | Ok _ => exact hd.1
  | Err _ => rw [hd.1]

/-- A refusal for room: from a related state, an event whose every spec
successor is beyond the capacity, and which has one, is refused (`Busy` for
a world event, `Pending` otherwise) with the engine unchanged. -/
theorem refused_of_steps (h : Rel c s a) {ev : fictionet_engine_http3.Event} {e : Http3Engine.Event}
    (he : EventRel ev e) (step : ∃ a', Http3Engine.Step c a e a')
    (over : ∀ a', Http3Engine.Step c a e a' → ¬ Output.Bounded (capacity s.config) a') :
    Http3.handle s ev = ok (.Err (if Output.world e then .Busy else .Pending), s) := by
  obtain ⟨o, ho, hp⟩ := prepare_prepared h he
  unfold Http3.handle
  rw [ho, bind_ok]
  cases o with
  | none => exact absurd step hp
  | some p =>
    obtain ⟨t, ch⟩ := p
    obtain ⟨a', st, charge, _⟩ := hp
    obtain ⟨b, hb, hbi⟩ := reserve_spec s ch
    have hbf : b = false := by
      cases b
      · rfl
      · exact absurd ((within_iff charge).mp (hbi.mp rfl)) (over a' st)
    subst hbf
    cases hw : Output.world e <;> simp [hb, world_spec he, hw]

/-! ## A Rust frame that names no spec frame

`Frame` is the one Rust event some of whose values name no spec event: a
SETTINGS value, GOAWAY ID or push ID above the variable-length-integer
maximum, or an `Unknown` frame of a defined, non-reserved type
(`frame_fits_iff`). For those, `handle_refines` has no `EventRel` to start
from; `prepare_unfit` and `handle_unfit` say what happens: no transition,
and `handle` refuses with the state unchanged. `handle_frame` is the case
split over every Rust `Frame` event. -/

theorem input_ready_frame (s : Engine ROWS LOWER UPPER) (w : U64) (f : fictionet_engine_http3.PeerFrame)
    (d : Bool) : ∃ b, Http3.input_ready s (.Frame w f d) = ok b := by
  unfold Http3.input_ready
  cases s.restart_pending with
  | some _ => exact ⟨_, rfl⟩
  | none => exact ⟨_, by simp only [fictionet_engine_http3.peer_input, Http3.is_server, client_spec, bind_ok]; rfl⟩

/-- `prepare` gives no transition for a Rust frame that names no spec
frame, on every state. -/
theorem prepare_unfit (h : Core c s a) (w : U64) {f : fictionet_engine_http3.PeerFrame} (d : Bool)
    (hn : fictionet_engine_http3.frame_fits f = ok false) :
    Http3.prepare s (.Frame w f d) = ok none := by
  simp only [Http3.prepare]
  by_cases hc : s.closed = true
  · simp only [hc, ↓reduceIte]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨b, hb⟩ := input_ready_frame s w f d
    rw [hb, bind_ok]
    cases b
    · rfl
    · simp only [↓reduceIte]; exact frame_unfit_none h w d hn

/-- `handle` refuses a Rust frame that names no spec frame: `Pending`, as
for every peer input with no transition, and the state is unchanged. -/
theorem handle_unfit (h : Core c s a) (w : U64) {f : fictionet_engine_http3.PeerFrame} (d : Bool)
    (hn : fictionet_engine_http3.frame_fits f = ok false) :
    Http3.handle s (.Frame w f d) = ok (.Err .Pending, s) := by
  unfold Http3.handle
  rw [prepare_unfit h w d hn, bind_ok]
  simp only [fictionet_engine_http3.world, bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- The refusal side is reached: a GOAWAY ID of 2^62, one past the
variable-length-integer maximum (RFC 9000 section 16), names no spec frame,
and `handle` refuses it on every state. -/
theorem goaway_unfit (h : Core c s a) (w : U64) (d : Bool) :
    Http3.handle s (.Frame w (.Goaway 4611686018427387904#u64) d) = ok (.Err .Pending, s) :=
  handle_unfit h w d (by simp [fictionet_engine_http3.frame_fits, fictionet_engine_http3.VARINT_MAX])

/-- Every Rust `Frame` event, on both sides: either it names a spec frame,
and `handle` is `Engine.submit` for every spec event it names, or it names
none, and `prepare` gives no transition and `handle` refuses with the state
unchanged. -/
theorem handle_frame (h : Rel c s a) (w : U64) (f : fictionet_engine_http3.PeerFrame) (d : Bool) :
    (∃ v, FrameRel f v ∧ ∀ x rp, ∃ out, Http3.handle s (.Frame w f d) = ok out ∧
        Handled c s a (.frame w.val v d x rp) out) ∨
      ((¬ ∃ v, FrameRel f v) ∧ Http3.prepare s (.Frame w f d) = ok none ∧
        Http3.handle s (.Frame w f d) = ok (.Err .Pending, s)) := by
  obtain ⟨b, hb, hbi⟩ := frame_fits_spec f
  cases b with
  | true =>
    obtain ⟨v, hv⟩ := hbi.mp rfl
    exact Or.inl ⟨v, hv, fun x rp => handle_refines h ⟨v, x, rp, hv, rfl⟩⟩
  | false =>
    exact Or.inr ⟨fun hv => by simpa using hbi.mpr hv, prepare_unfit h.toCore w d hb,
      handle_unfit h.toCore w d hb⟩

end Http3EngineRefines
