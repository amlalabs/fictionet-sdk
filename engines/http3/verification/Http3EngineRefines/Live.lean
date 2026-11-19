import Http3EngineRefines.Drain
import Http3EngineRefines.StopReading
import Http3EngineRefines.Goaway
import Http3EngineRefines.LiveFrame
import Http3EngineRefines.Decoder
import Http3EngineRefines.Encoder
import Http3EngineRefines.Encode
import Http3EngineRefines.FeedbackOne
import Http3EngineRefines.Sections
import Http3EngineRefines.TooLarge
import Http3EngineRefines.DataChunk

/-! # Every live event

Both sides of `prepare_live` for every event of the Rust `Event` type, and
of `prepare` on top of it: a closed connection takes only drains, an event
`InputReady` refuses has no step, and everything else is `prepare_live`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-! ## A stream the provider opened -/

theorem uni_offset_spec (d : fictionet_engine_http3.Direction) :
    fictionet_engine_http3.uni_offset d = ok (if d matches .Uni then 2#u64 else 0#u64) := by
  cases d <;> rfl

/-- `opened`: a critical stream's ticket goes to `startup`, any other to
`allocationComplete`. -/
theorem live_opened (h : Rel c s a) (closed : a.closed = false) (r : fictionet_engine_http3.OpenRequest)
    (w : U64) (ready : Http3Engine.InputReady c a (.opened (request r) w.val)) :
    ∃ o, Http3.prepare_live s (.Opened r w) = ok o ∧ Prepared c s a (.opened (request r) w.val) o := by
  simp only [Http3.prepare_live, Http3.prepare_opened, fictionet_engine_http3.critical_of_ticket]
  by_cases h0 : r.ticket = 0#u64
  · simp only [h0, ↓reduceIte, bind_ok]
    exact critical_opened h closed .Control r (by rw [h0]; rfl) w ready
  by_cases h1 : r.ticket = 1#u64
  · simp only [h0, ↓reduceIte]; simp only [h1, ↓reduceIte, bind_ok]
    exact critical_opened h closed .Encoder r (by rw [h1]; rfl) w ready
  by_cases h2 : r.ticket = 2#u64
  · simp only [h0, h1, ↓reduceIte]; simp only [h2, ↓reduceIte, bind_ok]
    exact critical_opened h closed .Decoder r (by rw [h2]; rfl) w ready
  simp only [h0, h1, h2, ↓reduceIte, bind_ok]
  have hti : 3 ≤ r.ticket.val := by
    have e0 : r.ticket.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
    have e1 : r.ticket.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq (by simpa using e))
    have e2 : r.ticket.val ≠ 2 := fun e => h2 (UScalar.eq_of_val_eq (by simpa using e))
    omega
  obtain ⟨m4, hm4, hm4v⟩ := u64_rem4 w
  have hbase : ∀ b : Bool, (if b then (0#u64 : U64) else 1#u64).val = if b then 0 else 1 := by
    intro b; cases b <;> rfl
  obtain ⟨i1, hi1, hi1v⟩ := u64_add (if decide (role s.config.role = Http3Spec.Role.client) then 0#u64 else 1#u64)
    (if r.direction matches .Uni then 2#u64 else 0#u64) (by
      rw [hbase]; cases r.direction <;> split <;> simp)
  simp only [Http3.prepare_application_opened, client_spec, uni_offset_spec, absent_spec h.toCore,
    pending_spec, holds_request_spec, available_spec, holds_some_spec, hm4, bind_ok]
  have e : (if decide (role s.config.role = Http3Spec.Role.client) = true then ok 0#u64 else ok 1#u64) =
      (ok (if decide (role s.config.role = Http3Spec.Role.client) then 0#u64 else 1#u64) : Result U64) := by
    split <;> rfl
  rw [e, bind_ok, hi1, bind_ok]
  apply app_opened_rest h closed r w ready hti m4 hm4v i1
  rw [hi1v, hbase, ← h.config.role]
  cases hd : r.direction <;> simp [direction]

/-! ## Every event of a live connection -/

/-- A Rust event other than a drain is a spec event other than a drain. -/
def Live : fictionet_engine_http3.Event → Prop
  | .Drain _ _ => False
  | _ => True

set_option linter.unusedTactic false in
theorem live_not_drain {ev : fictionet_engine_http3.Event} {e : Http3Engine.Event} (he : EventRel ev e)
    (lv : Live ev) : ∀ l u, e ≠ .drain l u := by
  intro l u he'
  subst he'
  cases ev <;> simp only [EventRel, Live] at he lv
  all_goals first
    | (obtain ⟨_, _, he⟩ := he; cases he; done)
    | (obtain ⟨_, _, _, _, he⟩ := he; cases he; done)
    | cases he

/-- Both sides of `prepare_live`, for every event but a drain, on a live
connection and an input `InputReady` admits. -/
theorem live_prepared (h : Rel c s a) (closed : a.closed = false) {ev : fictionet_engine_http3.Event}
    {e : Http3Engine.Event} (he : EventRel ev e) (lv : Live ev) (ready : Http3Engine.InputReady c a e) :
    ∃ o, Http3.prepare_live s ev = ok o ∧ Prepared c s a e o := by
  cases ev with
  | SendOpportunity => subst he; exact live_send h closed ready
  | OpenQpack k => subst he; exact live_qpack h closed k ready
  | Allocate d => subst he; exact live_allocate h closed d ready
  | AbandonAllocation d w => subst he; exact live_abandon h closed d w ready
  | RetireStream w => subst he; exact live_retire h closed w ready
  | Opened r w => subst he; exact live_opened h closed r w ready
  | OpenFailed r k => subst he; exact live_open_failed h closed r k ready
  | PeerOpen w =>
    subst he
    obtain ⟨o, ho, hp, _⟩ := live_peer_open h closed w ready
    exact ⟨o, ho, hp⟩
  | Prefix w kd stop => subst he; exact live_prefix h closed w kd stop ready
  | UnknownData w n =>
    obtain ⟨bytes, hlen, he⟩ := he
    subst he; exact live_unknown h closed w n bytes hlen ready
  | DataChunk w n =>
    obtain ⟨bytes, hlen, he⟩ := he
    subst he
    obtain ⟨o, ho, hp, _⟩ := live_data_chunk h closed w n bytes hlen ready
    exact ⟨o, ho, hp⟩
  | Malformed w f => subst he; exact live_malformed h closed w f ready
  | Decoder w i =>
    subst he
    obtain ⟨o, ho, hp, _⟩ := live_decoder h closed w i ready
    exact ⟨o, ho, hp⟩
  | Encoder w i =>
    subst he
    obtain ⟨o, ho, hp, _⟩ := live_encoder h closed w i ready
    exact ⟨o, ho, hp⟩
  | Finish w => subst he; exact live_finish h closed w ready
  | Reset w err => subst he; exact live_reset h closed w err ready
  | Stop w err => subst he; exact live_stop h closed w err ready
  | StopReading w => subst he; exact live_stop_reading h closed w ready
  | CancelRequest w err => subst he; exact live_cancel_request h closed w err ready
  | SendGoaway b =>
    subst he
    obtain ⟨o, ho, hp, _⟩ := live_send_goaway h closed b ready
    exact ⟨o, ho, hp⟩
  | GracefulClose =>
    subst he
    obtain ⟨o, ho, hp, _⟩ := live_graceful h closed ready
    exact ⟨o, ho, hp⟩
  | Feedback i =>
    subst he
    obtain ⟨o, ho, hp, _⟩ := live_feedback h closed i ready
    exact ⟨o, ho, hp⟩
  | Encode i =>
    subst he
    obtain ⟨o, ho, hp, _⟩ := live_encode h closed i ready
    exact ⟨o, ho, hp⟩
  | SectionRequired w push enc =>
    subst he
    obtain ⟨o, ho, hp, _⟩ := live_section_required h closed w push enc ready
    exact ⟨o, ho, hp⟩
  | SectionPrefix w push p =>
    subst he
    obtain ⟨o, ho, hp, _⟩ := live_section_prefix h closed w push p ready
    exact ⟨o, ho, hp⟩
  | SectionTooLarge w m =>
    subst he
    obtain ⟨o, ho, hp, _⟩ := live_section_too_large h closed w m ready
    exact ⟨o, ho, hp⟩
  | IncreasePush push =>
    subst he
    obtain ⟨o, ho, hp, _⟩ := live_increase_push h closed push ready
    exact ⟨o, ho, hp⟩
  | Frame w f d =>
    obtain ⟨v, x, rp, hf, rfl⟩ := he
    obtain ⟨o, ho, hp, _⟩ := live_frame h closed w f d hf ready
    exact ⟨o, ho, hp⟩
  | Tick now => subst he; exact live_tick h closed now ready
  | TransportActivity => subst he; exact live_activity h closed ready
  | EarlyOutcome epoch accepted => subst he; exact live_early h closed epoch accepted ready
  | EarlyRestarted old new => subst he; exact live_restarted h closed old new ready
  | Excessive => subst he; exact live_excessive h closed ready
  | Keepalive => subst he; exact live_keepalive h closed ready
  | IdleClose => subst he; exact live_idle h closed ready
  | AbortConnection => subst he; exact live_abort h closed ready
  | TransportClosed k => subst he; exact live_closed h closed k ready
  | OriginInvalid => subst he; exact live_origin h closed ready
  | ServiceUnavailable => subst he; exact live_fallback h closed ready
  | Drain l u => exact absurd lv (by simp [Live])

/-! ## `prepare`: closure, `InputReady`, then the live event -/

theorem input_ready_spec (h : Core c s a) {ev : fictionet_engine_http3.Event} {e : Http3Engine.Event}
    (he : EventRel ev e) :
    ∃ b, Http3.input_ready s ev = ok b ∧ (b = true ↔ Http3Engine.InputReady c a e) := by
  unfold Http3.input_ready Http3Engine.InputReady
  rw [h.restart, h.early, h.config.role]
  cases hr : s.restart_pending with
  | some x =>
    cases ev <;> simp only [EventRel] at he <;> (first | subst he | obtain ⟨_, _, rfl⟩ := he | obtain ⟨_, _, _, _, rfl⟩ := he) <;>
      simp [fictionet_engine_http3.restart_input]
  | none =>
    simp only [Http3.is_server, client_spec, bind_ok, Option.map_none]
    cases hro : s.config.role <;>
    cases ev <;> simp only [EventRel] at he <;> (first | subst he | obtain ⟨_, _, rfl⟩ := he | obtain ⟨_, _, _, _, rfl⟩ := he) <;>
      simp [fictionet_engine_http3.peer_input, role]

/-- The gate `prepare` puts before every event but a drain. -/
theorem gated (h : Rel c s a) {ev : fictionet_engine_http3.Event} {e : Http3Engine.Event}
    (he : EventRel ev e) (lv : Live ev) :
    ∃ o, (if s.closed = true then ok none else do
        let b ← Http3.input_ready s ev
        if b = true then Http3.prepare_live s ev else ok none) = ok o ∧ Prepared c s a e o := by
  have nd := live_not_drain he lv
  by_cases hc : s.closed = true
  · simp only [hc, ↓reduceIte]
    exact ⟨none, rfl, closed_no_step (by rw [h.closed]; exact hc) nd⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have closed : a.closed = false := by rw [h.closed]; simpa using hc
    obtain ⟨b, hb, hbi⟩ := input_ready_spec h.toCore he
    rw [hb, bind_ok]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨none, rfl, unready_no_step (fun r => by simpa using hbi.mpr r) nd⟩
    · simp only [↓reduceIte]
      exact live_prepared h closed he lv (hbi.mp rfl)

/-- Both sides of `prepare`, for every event of the Rust `Event` type. -/
theorem prepare_prepared (h : Rel c s a) {ev : fictionet_engine_http3.Event} {e : Http3Engine.Event}
    (he : EventRel ev e) : ∃ o, Http3.prepare s ev = ok o ∧ Prepared c s a e o := by
  cases ev with
  | Drain l u => subst he; simp only [Http3.prepare]; exact drain_prepared h l u
  | _ => simp only [Http3.prepare]; exact gated h he trivial
