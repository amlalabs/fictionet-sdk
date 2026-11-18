import Http3EngineRefines.Closing

/-! # Time, activity and closure transitions

Each theorem: for every engine state `s` related to a spec state `a` with
room (what `ready` checks) and every input, the translated transition
returns, and `Took` holds: accepted means the spec's `CoreStep` to a state
related to the result, refused means nothing changed. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)

set_option linter.unusedSimpArgs false

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

theorem emit_emit (a : Http3Engine.Connection) (l1 l2 : List Http3Engine.Lower)
    (u1 u2 : List fictionet_engine_http3.Upper) :
    Http3Engine.emit (Http3Engine.emit a l1 (u1.map upper)) l2 (u2.map upper) =
      Http3Engine.emit a (l1 ++ l2) ((u1 ++ u2).map upper) := by
  simp only [Http3Engine.emit, floor_upper]
  simp only [List.append_assoc, List.map_append]

theorem config_eta (cfg : fictionet_engine_http3.Config) : { cfg with role := cfg.role } = cfg := rfl

theorem role_flag (r : fictionet_engine_http3.Role) :
    (match r with
      | .Client => (ok (fictionet_engine_http3.Role.Client, true) : Result (fictionet_engine_http3.Role × Bool))
      | .Server => ok (.Server, false)) = ok (r, decide (role r = Http3Spec.Role.client)) := by
  cases r <;> rfl

/-- `tick`: time moves forward only. -/
theorem tick_took (h : Rel c s a) (now : U64) :
    ∃ b s', Http3.tick s now = ok (b, s') ∧ Took c s a (.tick now.val) b s' := by
  unfold Http3.tick
  by_cases hlt : now < s.now
  · exact ⟨false, s, by simp [hlt], took_refused⟩
  · have hle : a.now ≤ now.val := by rw [h.now]; have := (u64_lt now s.now).not.mp hlt; omega
    exact ⟨true, { s with now := now }, by simp [hlt],
      took_step (.tick a now.val hle) { h with now := rfl }⟩

/-- Transport activity. -/
theorem activity_took (h : Rel c s a) :
    Took c s a .transportActivity true { s with last_activity := s.now } :=
  took_step (.activity a) { h with lastActivity := h.now }

/-- RFC 9114 section 3.3: the origin is no longer usable. -/
theorem origin_took (h : Rel c s a) (room : a.upper.length < UPPER.val) :
    ∃ s', Http3.notify { s with origin_usable := false } .NewConnection = ok s' ∧
      Took c s a .originInvalid true s' := by
  have h1 : Rel c { s with origin_usable := false } { a with originUsable := false } :=
    { h with originUsable := rfl }
  obtain ⟨q, hs', hr⟩ := notify_rel h1 room .NewConnection
  refine ⟨_, hs', took_step (.originInvalid a) ?_⟩
  have e : a.pushIds.foldl (Http3Engine.rejectPush c) { a with originUsable := false } =
      { a with originUsable := false } := by rw [h.pushIds]; rfl
  rw [e]
  exact hr

/-- Service fallback. -/
theorem fallback_took (h : Rel c s a) (room : a.upper.length < UPPER.val) :
    ∃ s', Http3.notify s .Fallback = ok s' ∧ Took c s a .serviceUnavailable true s' := by
  obtain ⟨q, hs', hr⟩ := notify_rel h room .Fallback
  exact ⟨_, hs', took_step (.fallback a) hr⟩

/-- Abort. -/
theorem abort_took (h : Rel c s a) (roomL : a.lower.length < LOWER.val)
    (roomU : a.upper.length < UPPER.val) :
    ∃ s', Http3.connection_error s .NoError = ok s' ∧ Took c s a .abortConnection true s' := by
  obtain ⟨s', hs', hr⟩ := connection_error_rel h roomL roomU .NoError
  exact ⟨s', hs', took_step (.abortConnection a) hr⟩

/-- `CloseCause.Valid`, as the engine decides it. -/
def causeValid : fictionet_engine_http3.CloseCause → Bool
  | .Application code => decide (code.val < 2 ^ 62)
  | .Transport code => decide (code.val < 2 ^ 62)
  | _ => true

theorem causeValid_iff (k : fictionet_engine_http3.CloseCause) :
    causeValid k = true ↔ (cause k).Valid := by
  cases k <;> simp [causeValid, cause, Http3Stream.CloseCause.Valid, Http3Stream.streamBound]
  rename_i alert
  have := alert.hmax
  scalar_tac

theorem cause_valid_spec (k : fictionet_engine_http3.CloseCause) :
    fictionet_engine_http3.cause_valid k = ok (causeValid k) := by
  obtain ⟨v, hv, hvv⟩ := code_bound
  cases k <;> simp [fictionet_engine_http3.cause_valid, causeValid, hv, u64_lt, hvv]

/-- A client told to fall back (H3_VERSION_FALLBACK, RFC 9114 section 8.1). -/
def fallbackFlag (r : fictionet_engine_http3.Role) : fictionet_engine_http3.CloseCause → Bool
  | .Application code => decide (role r = Http3Spec.Role.client) && decide (code.val = 0x110)
  | _ => false

theorem asks_fallback_spec (r : fictionet_engine_http3.Role) (k : fictionet_engine_http3.CloseCause) :
    fictionet_engine_http3.asks_fallback r k = ok (fallbackFlag r k) := by
  cases r <;> cases k <;>
    simp [fictionet_engine_http3.asks_fallback, fictionet_engine_http3.is_fallback_code, fallbackFlag,
      role, version_fallback, u64_eq]

theorem provider_closed_eq (hc : c.role = role r) (k : fictionet_engine_http3.CloseCause) :
    Http3Engine.providerClosed c a (cause k) = Http3Engine.emit { a with closed := true } []
      ((upper (.Closed k)) :: if fallbackFlag r k then [upper .Fallback] else []) := by
  unfold Http3Engine.providerClosed
  cases k <;> simp [cause, fallbackFlag, upper, hc, Http3Engine.Error.code, Http3Spec.H3Error.code,
    beq_iff_eq]

/-- RFC 9114 sections 5.4 and 8: provider closure keeps its cause. -/
theorem transport_closed_took (h : Rel c s a) (room : a.upper.length + 2 ≤ UPPER.val)
    (k : fictionet_engine_http3.CloseCause) :
    ∃ b s', Http3.transport_closed s k = ok (b, s') ∧
      Took c s a (.transportClosed (cause k)) b s' := by
  unfold Http3.transport_closed
  rw [cause_valid_spec]
  simp only [bind_ok]
  cases hv : causeValid k with
  | false => exact ⟨false, s, rfl, took_refused⟩
  | true =>
    have valid := (causeValid_iff k).mp hv
    simp only [↓reduceIte, asks_fallback_spec, bind_ok]
    have h1 : Rel c { s with closed := true } { a with closed := true } := { h with closed := rfl }
    obtain ⟨q1, hs1, hr1⟩ := notify_rel h1 (by show a.upper.length < UPPER.val; omega) (.Closed k)
    simp only [hs1, bind_ok]
    cases hf : fallbackFlag s.config.role k with
    | true =>
      obtain ⟨q2, hs2, hr2⟩ := notify_rel hr1 (by simp [Http3Engine.emit]; omega) .Fallback
      refine ⟨true, { { { s with closed := true } with upper := q1 } with upper := q2 },
        by simp [hs2], took_step (.transportClosed a (cause k) valid) ?_⟩
      rw [provider_closed_eq h.config.role k, hf]
      have e : Http3Engine.emit { a with closed := true } []
          ((upper (.Closed k)) :: if true = true then [upper .Fallback] else []) =
          Http3Engine.emit (Http3Engine.emit { a with closed := true } [] [upper (.Closed k)])
            [] [upper .Fallback] := by
        rw [show [upper (.Closed k)] = [fictionet_engine_http3.Upper.Closed k].map upper from rfl,
          show [upper .Fallback] = [fictionet_engine_http3.Upper.Fallback].map upper from rfl, emit_emit]
        rfl
      rw [e]; exact hr2
    | false =>
      refine ⟨true, _, rfl, took_step (.transportClosed a (cause k) valid) ?_⟩
      rw [provider_closed_eq h.config.role k, hf]
      exact hr1

/-- RFC 9114 section 10.5: the unknown-octet allowance was exceeded. -/
theorem excessive_took (h : Rel c s a) (roomL : a.lower.length < LOWER.val)
    (roomU : a.upper.length < UPPER.val) :
    ∃ b s', Http3.excessive s = ok (b, s') ∧ Took c s a .excessive b s' := by
  unfold Http3.excessive
  by_cases hx : s.config.maximum_unknown_bytes < s.unknown_bytes
  · obtain ⟨s', hs', hr⟩ := connection_error_rel h roomL roomU .ExcessiveLoad
    refine ⟨true, s', by simp [hx, hs'], took_step (.excessive a (Or.inr ?_)) hr⟩
    rw [h.config.unknownBytes, h.unknownBytes]
    exact (u64_lt _ _).mp hx
  · exact ⟨false, s, by simp [hx], took_refused⟩

theorem client_spec (r : fictionet_engine_http3.Role) :
    fictionet_engine_http3.client r = ok (decide (role r = Http3Spec.Role.client)) := by
  cases r <;> rfl

theorem zero_val : (0#u64 : U64).val = 0 := rfl

/-- RFC 9114 section 5.4: idle closure once admitted exchanges are drained. -/
theorem idle_close_took (h : Rel c s a) (room : a.upper.length + 2 ≤ UPPER.val) :
    ∃ b s', Http3.idle_close s = ok (b, s') ∧ Took c s a .idleClose b s' := by
  unfold Http3.idle_close
  rw [elapsed_spec]
  simp only [bind_ok]
  by_cases hgo : s.messages = 0#u64 ∧ s.last_activity.val + s.config.idle_timeout.val ≤ s.now.val
  · obtain ⟨hz, hdue⟩ := hgo
    have hz' : s.messages.val = 0 := by rw [hz]; rfl
    have drained := drained_of_none h hz'
    have due : a.lastActivity + c.idleTimeoutMilliseconds ≤ a.now := by
      rw [h.lastActivity, h.config.idleTimeout, h.now]; exact hdue
    have hcond : (decide (s.messages = 0#u64) &&
        decide (s.last_activity.val + s.config.idle_timeout.val ≤ s.now.val)) = true := by
      simp [hz, hdue]
    have h1 : Rel c { s with closed := true } { a with closed := true } := { h with closed := rfl }
    obtain ⟨q1, hs1, hr1⟩ := notify_rel h1 (by show a.upper.length < UPPER.val; omega) (.Closed .IdleTimeout)
    simp only [hcond, ↓reduceIte, hs1, bind_ok, client_spec]
    by_cases hc : c.role = .client
    · have hcl : role s.config.role = Http3Spec.Role.client := by rw [← h.config.role]; exact hc
      obtain ⟨q2, hs2, hr2⟩ := notify_rel hr1 (by simp [Http3Engine.emit]; omega) .NewConnection
      refine ⟨true, { { { s with closed := true } with upper := q1 } with upper := q2 },
        by simp [hcl, hs2], took_step (.idleClose a due drained) ?_⟩
      have e : Http3Engine.emit { a with closed := true } []
          ([.closed .idleTimeout] ++ if c.role = .client then [.newConnection] else []) =
          Http3Engine.emit (Http3Engine.emit { a with closed := true } [] [upper (.Closed .IdleTimeout)])
            [] [upper .NewConnection] := by
        rw [show [upper (.Closed .IdleTimeout)] = [fictionet_engine_http3.Upper.Closed .IdleTimeout].map upper from rfl,
          show [upper .NewConnection] = [fictionet_engine_http3.Upper.NewConnection].map upper from rfl,
          emit_emit]
        simp [hc, upper, cause]
      rw [e]; exact hr2
    · have hcl : ¬ role s.config.role = Http3Spec.Role.client := by rw [← h.config.role]; exact hc
      refine ⟨true, { { s with closed := true } with upper := q1 }, by simp [hcl],
        took_step (.idleClose a due drained) ?_⟩
      have e : Http3Engine.emit { a with closed := true } []
          ([.closed .idleTimeout] ++ if c.role = .client then [.newConnection] else []) =
          Http3Engine.emit { a with closed := true } [] [upper (.Closed .IdleTimeout)] := by
        simp [hc, upper, cause]
      rw [e]; exact hr1
  · have hno : (decide (s.messages = 0#u64) &&
        decide (s.last_activity.val + s.config.idle_timeout.val ≤ s.now.val)) = false := by
      simpa using hgo
    exact ⟨false, s, by simp only [hno, Bool.false_eq_true, ↓reduceIte], took_refused⟩

/-- RFC 9114 section 5.1: a client waiting for a response keeps the
connection alive near half the idle timeout. -/
theorem keepalive_took (h : Rel c s a) (room : a.lower.length < LOWER.val) :
    ∃ b s', Http3.keepalive s = ok (b, s') ∧ Took c s a .keepalive b s' := by
  unfold Http3.keepalive
  obtain ⟨half, hhalf, hhv⟩ := u64_div2 s.config.idle_timeout
  simp only [client_spec, hhalf, elapsed_spec, bind_ok]
  by_cases hgo : role s.config.role = Http3Spec.Role.client ∧ s.messages.val ≠ 0 ∧
      s.last_activity.val + half.val ≤ s.now.val
  · obtain ⟨hcl, hm, hdue⟩ := hgo
    have hm' : s.messages > 0#u64 := (u64_lt 0#u64 s.messages).mpr (by rw [zero_val]; omega)
    have hcond : (decide (role s.config.role = Http3Spec.Role.client) && decide (s.messages > 0#u64) &&
        decide (s.last_activity.val + half.val ≤ s.now.val)) = true := by
      simp [hcl, hm', hdue]
    obtain ⟨d, hs', hr'⟩ := command_rel h room .Keepalive rfl
    refine ⟨true, { s with lower := d }, by simp only [hcond, ↓reduceIte, hs', bind_ok], ?_⟩
    obtain ⟨id, r, hs, hk, hc, ho⟩ := not_drained_of_some h hm
    have needed : c.role = .client ∧ ∃ id r, a.streams id = some r ∧
        (r.kind = .request ∨ ∃ push, r.kind = .push push) ∧ r.receiving.complete = false ∧
        r.receivingOpen = true := ⟨by rw [h.config.role]; exact hcl, id, r, hs, Or.inl hk, hc, ho⟩
    have near : a.lastActivity + c.idleTimeoutMilliseconds / 2 ≤ a.now := by
      have e1 := h.lastActivity
      have e2 := h.config.idleTimeout
      have e3 := h.now
      omega
    exact took_step (.keepalive a needed near) hr'
  · have hno : (decide (role s.config.role = Http3Spec.Role.client) && decide (s.messages > 0#u64) &&
        decide (s.last_activity.val + half.val ≤ s.now.val)) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hcl, hm⟩, hdue⟩ := hc
      have := (u64_lt _ _).mp hm
      rw [zero_val] at this
      exact hgo ⟨hcl, by omega, hdue⟩
    exact ⟨false, s, by simp only [hno, Bool.false_eq_true, ↓reduceIte], took_refused⟩

end Http3EngineRefines
