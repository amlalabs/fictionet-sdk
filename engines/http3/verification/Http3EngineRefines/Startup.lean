import Http3EngineRefines.RowSteps

/-! # Control and QPACK stream startup

The send opportunity that asks for the control stream, the QPACK stream
requests, a critical stream's opening (its type, and the control stream's
SETTINGS, ahead of everything queued) and its failure (RFC 9114 sections
6.2.1 and 7.2.4.2, RFC 9204 section 4.2). -/

open Aeneas Aeneas.Std Result
open TableProofs (Distinct)
open fictionet_engine_http3 (Http3)

set_option linter.unusedSimpArgs false

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-- Outside a restart, no command is an epoch barrier. -/
theorem no_barriers (h : Rel c s a) (hn : a.restartPending = none) :
    a.lower.filter Http3Engine.Lower.epochBarrier = [] ∧
      a.lower.filter (fun out => !out.epochBarrier) = a.lower := by
  have hall := h.barriers hn
  constructor
  · rw [List.filter_eq_nil_iff]
    intro out hout
    simp [hall out hout]
  · rw [List.filter_eq_self]
    intro out hout
    simp [hall out hout]

/-- No decoder feedback is owed: the flush changes nothing. -/
theorem flush_rel (h : Rel c s a) : Http3Engine.flushFeedback a = a := by
  unfold Http3Engine.flushFeedback
  split
  · rfl
  · have hf := h.feedback
    have hr := h.reported
    simp only [hf, List.isEmpty_nil, ↓reduceIte]
    have hz : a.qpack.decoding.insertCount - a.qpack.reportedReceived = 0 := by omega
    simp [hz]

/-- A command queued ahead of all the others, outside a restart. -/
theorem command_first_rel (h : Rel c s a) (room : a.lower.length < LOWER.val)
    (o : fictionet_engine_http3.Lower) (plain : (lower c o).epochBarrier = false)
    (_hn : a.restartPending = none) :
    ∃ d, Http3.command_first s o = ok { s with lower := d } ∧
      Rel c { s with lower := d } { a with lower := lower c o :: a.lower } := by
  obtain ⟨xs, hxs, hxa, hxl⟩ := lower_length h
  obtain ⟨d, hd, hdh⟩ := command_first_ok s xs hxs (by omega) o
  refine ⟨d, hd, { h with
    lowerHeld := ⟨o :: xs, hdh, by simp [hxa]⟩
    barriers := by
      intro hr out hout
      simp only [List.mem_cons] at hout
      rcases hout with hout | hout
      · rw [hout]; exact plain
      · exact h.barriers hr out hout }⟩

theorem ticket_spec (k : fictionet_engine_http3.Critical) :
    ∃ t : U64, fictionet_engine_http3.Critical.ticket k = ok t ∧ t.val = (critical k).ticket := by
  cases k
  · exact ⟨0#u64, rfl, rfl⟩
  · exact ⟨1#u64, rfl, rfl⟩
  · exact ⟨2#u64, rfl, rfl⟩

/-- `requestCritical`: ask for a critical stream ahead of queued output. -/
theorem request_critical_rel (h : Rel c s a) (room : a.lower.length < LOWER.val)
    (hn : a.restartPending = none) (k : fictionet_engine_http3.Critical) :
    ∃ s', Http3.request_critical s k = ok s' ∧
      Rel c s' (Http3Engine.requestCritical a (critical k)) := by
  obtain ⟨t, ht, htv⟩ := ticket_spec k
  let r : fictionet_engine_http3.OpenRequest := ⟨s.epoch, t, .Uni⟩
  have h0 : Rel c { s with opening := some r } { a with opening := some (request r) } :=
    { h with opening := rfl }
  obtain ⟨d, hd, hr⟩ := command_first_rel h0 room (.RequestOpen r) rfl hn
  refine ⟨_, by simp only [Http3.request_critical, ht, bind_ok]; exact hd, ?_⟩
  obtain ⟨hb, hnb⟩ := no_barriers h hn
  have e : Http3Engine.requestCritical a (critical k) =
      { { a with opening := some (request r) } with lower := lower c (.RequestOpen r) :: a.lower } := by
    unfold Http3Engine.requestCritical Http3Engine.criticalRequest
    simp only [hb, hnb, List.nil_append, List.singleton_append]
    simp [r, request, lower, direction, h.epoch, htv]
  rw [e]
  exact hr

theorem missing_spec (k : fictionet_engine_http3.Critical) :
    Http3.missing s k = ok (match k with
      | .Control => s.local_control.isNone
      | .Encoder => s.local_encoder.isNone
      | .Decoder => s.local_decoder.isNone) := by
  cases k <;> simp [Http3.missing, holds_some_spec]

theorem missing_iff (h : Rel c s a) (k : fictionet_engine_http3.Critical) :
    (match k with
      | .Control => s.local_control.isNone
      | .Encoder => s.local_encoder.isNone
      | .Decoder => s.local_decoder.isNone) = Http3Engine.missingCritical a (critical k) := by
  cases k <;> simp [Http3Engine.missingCritical, critical, h.localControl, h.localEncoder, h.localDecoder]

/-- The send opportunity: ask for the control stream when nothing else is
being opened (`requestStartup`, then the empty feedback flush). -/
theorem send_took (h : Rel c s a) (room : a.lower.length < LOWER.val)
    (hn : a.restartPending = none) :
    ∃ s', Http3.request_startup s = ok s' ∧ Took c s a .sendOpportunity true s' := by
  unfold Http3.request_startup
  simp only [holds_any_request_spec, holds_some_spec, bind_ok]
  have hbusy : (a.opening.isSome || a.applicationUni.isSome) =
      (s.opening.isSome || s.application_uni.isSome) := by
    simp [h.opening, h.applicationUni]
  by_cases hb : (s.opening.isSome || s.application_uni.isSome) = true
  · refine ⟨s, by simp [hb], took_step (.startup a) ?_⟩
    have e : Http3Engine.requestStartup a = a := by
      unfold Http3Engine.requestStartup
      rw [hbusy, hb]; rfl
    rw [e, flush_rel h]; exact h
  · have hb' : (s.opening.isSome || s.application_uni.isSome) = false := by simpa using hb
    by_cases hc : s.local_control.isSome = true
    · refine ⟨s, by simp [hb', hc], took_step (.startup a) ?_⟩
      have hnext : Http3Engine.nextCritical a = none := by
        unfold Http3Engine.nextCritical
        have hl : a.localControl ≠ none := by
          rw [h.localControl]; cases hs : s.local_control <;> simp_all
        simp [hl, h.feedback, h.reported, Nat.not_lt.mpr h.reported]
      have e : Http3Engine.requestStartup a = a := by
        unfold Http3Engine.requestStartup
        rw [hbusy, hb', hnext]; rfl
      rw [e, flush_rel h]; exact h
    · have hc' : s.local_control = none := by cases hs : s.local_control <;> simp_all
      obtain ⟨s', hs', hr⟩ := request_critical_rel h room hn .Control
      refine ⟨s', by simp [hb', hc', hs'], took_step (.startup a) ?_⟩
      have hnext : Http3Engine.nextCritical a = some .control := by
        unfold Http3Engine.nextCritical
        simp [h.localControl, hc']
      have e : Http3Engine.requestStartup a = Http3Engine.requestCritical a (critical .Control) := by
        unfold Http3Engine.requestStartup
        rw [hbusy, hb', hnext]; rfl
      rw [e, flush_rel hr]; exact hr

/-- RFC 9204 section 4.2: an encoder or decoder stream is requested. -/
theorem open_qpack_took (h : Rel c s a) (room : a.lower.length < LOWER.val)
    (hn : a.restartPending = none) (k : fictionet_engine_http3.Critical) :
    ∃ b s', Http3.open_qpack s k = ok (b, s') ∧ Took c s a (.openQpack (critical k)) b s' := by
  unfold Http3.open_qpack
  simp only [holds_some_spec, holds_any_request_spec, missing_spec, bind_ok]
  rw [missing_iff h k]
  have hq : fictionet_engine_http3.is_qpack k = ok (decide (critical k ≠ .control)) := by
    cases k <;> rfl
  simp only [hq, bind_ok]
  by_cases hv : Http3Engine.CanRequestQpack a (critical k)
  · obtain ⟨hk, hcontrol, hmiss, hopen, huni⟩ := hv
    have hcond : (decide (critical k ≠ .control) && s.local_control.isSome &&
        Http3Engine.missingCritical a (critical k) && decide (¬ s.opening.isSome = true) &&
        decide (¬ s.application_uni.isSome = true)) = true := by
      have h1 : s.local_control.isSome = true := by
        rw [h.localControl] at hcontrol; cases hs : s.local_control <;> simp_all
      have h2 : s.opening = none := by
        rw [h.opening] at hopen; cases hs : s.opening <;> simp_all
      have h3 : s.application_uni = none := by
        rw [h.applicationUni] at huni; cases hs : s.application_uni <;> simp_all
      simp [hk, h1, hmiss, h2, h3]
    obtain ⟨s', hs', hr⟩ := request_critical_rel h room hn k
    exact ⟨true, s', by simp only [hcond, ↓reduceIte, hs', bind_ok],
      took_step (.openQpack a (critical k) ⟨hk, hcontrol, hmiss, hopen, huni⟩) hr⟩
  · have hcond : (decide (critical k ≠ .control) && s.local_control.isSome &&
        Http3Engine.missingCritical a (critical k) && decide (¬ s.opening.isSome = true) &&
        decide (¬ s.application_uni.isSome = true)) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      apply hv
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨hk, h1⟩, hmiss⟩, h2⟩, h3⟩ := hc
      refine ⟨hk, ?_, hmiss, ?_, ?_⟩
      · rw [h.localControl]; cases hs : s.local_control <;> simp_all
      · rw [h.opening]; cases hs : s.opening <;> simp_all
      · rw [h.applicationUni]; cases hs : s.application_uni <;> simp_all
    exact ⟨false, s, by simp only [hcond, Bool.false_eq_true, ↓reduceIte], took_refused⟩

end Http3EngineRefines
