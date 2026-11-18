import Http3EngineRefines.Opening

/-! # Opening streams

A critical stream's completion (`CoreStep.opened`), an application
allocation and its completion (`allocate`, `allocated`), either one's
failure (`openFailed`, `allocationFailed`) and an unused allocation
returned (`abandonAllocation`). RFC 9000 sections 2.1 and 4.6; RFC 9114
sections 6.1, 6.2.1 and 7.2.4.2. -/

open Aeneas Aeneas.Std Result
open TableProofs (Distinct)
open fictionet_engine_http3 (Http3)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-- The row of a local critical stream. -/
def criticalRow (k : fictionet_engine_http3.Critical) : fictionet_engine_http3.Row :=
  match k with
  | .Control => ⟨.Control, true, false, true, true⟩
  | .Encoder => ⟨.Encoder, true, false, true, false⟩
  | .Decoder => ⟨.Decoder, true, false, true, false⟩

theorem local_not_peer (_h : Rel c s a) (w : U64)
    (hpar : w.val % 4 = if c.role = .client then 2 else 3) (bidi : Bool) :
    peerPred c bidi w.val = false := by
  simp only [peerPred, Http3Engine.localStreamId, Bool.and_eq_false_iff, Bool.not_eq_false']
  left
  split at hpar <;> simp_all <;> omega

/-- The critical stream's row added, on the engine and in the spec. -/
theorem add_critical (h : Rel c s a) (k : fictionet_engine_http3.Critical) (w : U64)
    (fresh : Http3Engine.FreshUni c a w.val) (hvac : (s.rows.rows.val.findIdx? Option.isNone).isSome = true) :
    ∃ t, Http3.add_row s w (criticalRow k) = ok { s with rows := t } ∧
      Rel c { s with rows := t } (Http3Engine.putStream a w.val (row (criticalRow k))) := by
  obtain ⟨_, habs, _, hpar⟩ := fresh
  have hl : lookup s.rows.rows.val w.val = none := by
    rw [h.streams] at habs; cases hlk : lookup s.rows.rows.val w.val <;> simp_all
  obtain ⟨t, ht, hd, hlook, hperm⟩ := add_row_ok s h.distinct w hl hvac (criticalRow k)
  refine ⟨t, ht, ?_⟩
  have hr := rel_put_new h w (criticalRow k) t hd hlook hperm hl s.peer_bidi s.peer_uni s.messages
    (by rw [local_not_peer h w hpar true]; simp) (by rw [local_not_peer h w hpar false]; simp)
    (by cases k <;> simp [criticalRow, kind])
    (by cases k <;> simp [criticalRow, kind])
  exact hr

/-- `startup`, for each critical stream. -/
theorem startup_rel (h : Rel c s a) (room : a.lower.length + 2 ≤ LOWER.val)
    (hn : a.restartPending = none) (k : fictionet_engine_http3.Critical) (w : U64)
    (fresh : Http3Engine.FreshUni c a w.val) (hvac : (s.rows.rows.val.findIdx? Option.isNone).isSome = true) :
    ∃ s', Http3.startup s k w = ok s' ∧ Rel c s' (Http3Engine.startup c a (critical k) w.val) := by
  cases k with
  | Control =>
    have h0 : Rel c { s with opening := none, local_control := some w }
        { a with opening := none, localControl := some w.val } :=
      { h with opening := rfl, localControl := rfl }
    have fresh0 : Http3Engine.FreshUni c { a with opening := none, localControl := some w.val } w.val := fresh
    obtain ⟨t, ht, h1⟩ := add_critical h0 .Control w fresh0 hvac
    have hn1 : (Http3Engine.putStream { a with opening := none, localControl := some w.val } w.val
        (row (criticalRow .Control))).restartPending = none := hn
    obtain ⟨d1, hd1, h2⟩ := command_first_rel h1 (by simp [Http3Engine.putStream]; omega)
      (.Settings w) rfl hn1
    obtain ⟨d2, hd2, h3⟩ := command_first_rel h2 (by simp [Http3Engine.putStream]; omega)
      (.Prefix w .Control) rfl hn1
    refine ⟨{ { { { s with opening := none, local_control := some w } with rows := t } with lower := d1 } with lower := d2 }, ?_, ?_⟩
    · unfold Http3.startup
      simp only [criticalRow] at ht
      rw [ht]; simp only [bind_ok]; rw [hd1]; simp only [bind_ok]; exact hd2
    · obtain ⟨hb, hnb⟩ := no_barriers h hn
      convert h3 using 1
      unfold Http3Engine.startup
      simp only [hb, hnb, h.deferred, List.map_nil, List.append_nil, List.nil_append]
      simp [Http3Engine.putStream, lower, critical, criticalRow, row, kind, Http3Engine.Critical.type]
  | Encoder =>
    have h0 : Rel c { s with opening := none, local_encoder := some w }
        { a with opening := none, localEncoder := some w.val } :=
      { h with opening := rfl, localEncoder := rfl }
    have fresh0 : Http3Engine.FreshUni c { a with opening := none, localEncoder := some w.val } w.val := fresh
    obtain ⟨t, ht, h1⟩ := add_critical h0 .Encoder w fresh0 hvac
    obtain ⟨d1, hd1, h2⟩ := command_rel h1 (by simp [Http3Engine.putStream]; omega)
      (.Prefix w .Encoder) rfl
    refine ⟨{ { { s with opening := none, local_encoder := some w } with rows := t } with lower := d1 }, ?_, ?_⟩
    · unfold Http3.startup
      simp only [criticalRow] at ht
      rw [ht]; simp only [bind_ok]; exact hd1
    · convert h2 using 1
      simp [Http3Engine.startup, lower, critical, criticalRow, row, kind, Http3Engine.Critical.type]
  | Decoder =>
    have h0 : Rel c { s with opening := none, local_decoder := some w }
        { a with opening := none, localDecoder := some w.val } :=
      { h with opening := rfl, localDecoder := rfl }
    have fresh0 : Http3Engine.FreshUni c { a with opening := none, localDecoder := some w.val } w.val := fresh
    obtain ⟨t, ht, h1⟩ := add_critical h0 .Decoder w fresh0 hvac
    obtain ⟨d1, hd1, h2⟩ := command_rel h1 (by simp [Http3Engine.putStream]; omega)
      (.Prefix w .Decoder) rfl
    refine ⟨{ { { s with opening := none, local_decoder := some w } with rows := t } with lower := d1 }, ?_, ?_⟩
    · unfold Http3.startup
      simp only [criticalRow] at ht
      rw [ht]; simp only [bind_ok]; exact hd1
    · convert h2 using 1
      simp [Http3Engine.startup, lower, critical, criticalRow, row, kind, Http3Engine.Critical.type]

/-- `CoreStep.opened`: a critical stream's request completes. -/
theorem critical_opened_took (h : Rel c s a) (room : a.lower.length + 2 ≤ LOWER.val)
    (hn : a.restartPending = none) (k : fictionet_engine_http3.Critical)
    (r : fictionet_engine_http3.OpenRequest) (hk : r.ticket.val = (critical k).ticket) (w : U64) :
    ∃ b s', Http3.critical_opened s k r w = ok (b, s') ∧
      Took c s a (.opened (request r) w.val) b s' := by
  obtain ⟨fb, hfb, hfbv⟩ := fresh_uni_spec h w
  obtain ⟨db, hdb, hdbv⟩ := dispatched_spec h r
  unfold Http3.critical_opened
  simp only [holds_request_spec, missing_spec, hfb, has_vacancy_spec, bind_ok]
  rw [missing_iff h k]
  have hdir : fictionet_engine_http3.is_uni r.direction = ok (decide (direction r.direction = .uni)) := by
    cases hd : r.direction <;> rfl
  simp only [hdir, bind_ok]
  by_cases hgo : s.opening.map request = some (request r) ∧ r.epoch = s.epoch ∧
      direction r.direction = .uni ∧ Http3Engine.missingCritical a (critical k) = true ∧ fb = true ∧
      (s.rows.rows.val.findIdx? Option.isNone).isSome = true
  · obtain ⟨hop, hep, hdu, hmiss, hfr, hvac⟩ := hgo
    have hcond : (decide (s.opening.map request = some (request r)) && decide (r.epoch = s.epoch) &&
        decide (direction r.direction = .uni) && Http3Engine.missingCritical a (critical k) && fb &&
        (s.rows.rows.val.findIdx? Option.isNone).isSome) = true := by
      simp [hop, hep, hdu, hmiss, hfr, hvac]
    simp only [hcond, ↓reduceIte, hdb, bind_ok]
    cases db with
    | false => exact ⟨false, s, rfl, took_refused⟩
    | true =>
      have fresh := hfbv.mp hfr
      obtain ⟨s', hs', hr⟩ := startup_rel h room hn k w fresh hvac
      refine ⟨true, s', by simp [hs'],
        took_step (a' := Http3Engine.flushFeedback (Http3Engine.startup c a (critical k) w.val)) ?_ ?_⟩
      · have pending : a.opening = some (request r) := by rw [h.opening]; exact hop
        have correlated : request r = Http3Engine.criticalRequest a (critical k) := by
          unfold Http3Engine.criticalRequest request
          rw [h.epoch, hep, hk, hdu]
        exact .opened a (request r) (critical k) w.val pending correlated (hdbv.mp rfl) hmiss fresh
      · rw [flush_rel hr]; exact hr
  · have hcond : (decide (s.opening.map request = some (request r)) && decide (r.epoch = s.epoch) &&
        decide (direction r.direction = .uni) && Http3Engine.missingCritical a (critical k) && fb &&
        (s.rows.rows.val.findIdx? Option.isNone).isSome) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      apply hgo
      simpa using hc
    exact ⟨false, s, by simp only [hcond, Bool.false_eq_true, ↓reduceIte], took_refused⟩

end Http3EngineRefines
