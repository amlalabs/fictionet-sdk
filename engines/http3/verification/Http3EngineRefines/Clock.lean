import Http3EngineRefines.Steps

/-! # The clock, closure and the connection-wide events

Both sides of `prepare_live` for `tick`, `transportActivity`, `excessive`,
`abortConnection`, `transportClosed`, `originInvalid`,
`serviceUnavailable`, `gracefulClose`, `keepalive` and `idleClose` (RFC 9114
sections 3.2, 5 and 8). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-! ## Rows, as the spec reads them -/

theorem streams_mem (h : Core c s a) {id : Nat} {r : Http3Engine.Stream}
    (hs : a.streams id = some r) : id ∈ a.streamIds := by
  obtain ⟨rs, _, _, hids, hst⟩ := h.rowsHeld
  rw [hst] at hs
  obtain ⟨v, _, p, hp, hpid, _⟩ := lookup_some hs
  rw [hids, List.mem_map]
  exact ⟨p, hp, hpid⟩

theorem row_of (h : Core c s a) {id : Nat} {r : Http3Engine.Stream}
    (hs : a.streams id = some r) : ∃ v, r = row v := by
  obtain ⟨rs, _, _, _, hst⟩ := h.rowsHeld
  rw [hst] at hs
  obtain ⟨v, hv, _⟩ := lookup_some hs
  exact ⟨v, hv⟩

theorem row_kind_not_push (h : Core c s a) {id : Nat} {r : Http3Engine.Stream}
    (hs : a.streams id = some r) (p : Nat) : r.kind ≠ .push p := by
  obtain ⟨v, rfl⟩ := row_of h hs
  cases hk : v.kind <;> simp [row, kind, hk]

/-- No request row is in the spec state exactly when the engine counts none. -/
theorem no_request_iff (h : Core c s a) :
    s.messages.val = 0 ↔ ∀ id r, a.streams id = some r → r.kind ≠ .request := by
  rw [h.messages, List.countP_eq_zero]
  constructor
  · intro hz id r hs hk
    have := hz id (streams_mem h hs)
    simp [isRequest, hs, hk] at this
  · intro hn id _ hreq
    simp only [isRequest] at hreq
    cases hs : a.streams id with
    | none => simp [hs] at hreq
    | some r =>
      simp [hs] at hreq
      exact hn id r hs hreq

theorem drained_iff (h : Core c s a) : Http3Engine.Drained a ↔ s.messages.val = 0 := by
  constructor
  · intro ⟨hd, _⟩
    rw [no_request_iff h]
    intro id r hs hk
    have := (hd id r hs (Or.inl hk)).2
    rw [(h.requestsOpen id r hs hk).1] at this
    cases this
  · intro hz
    refine ⟨fun id r hs hk => ?_, fun push p hp => by rw [h.unfilled.pushes push] at hp; cases hp⟩
    rcases hk with hk | ⟨p, hk⟩
    · exact absurd hk ((no_request_iff h).mp hz id r hs)
    · exact absurd hk (row_kind_not_push h hs p)

theorem awaiting_iff (h : Core c s a) :
    (∃ id r, a.streams id = some r ∧ (r.kind = .request ∨ ∃ push, r.kind = .push push) ∧
      r.receiving.complete = false ∧ r.receivingOpen = true) ↔ s.messages.val ≠ 0 := by
  constructor
  · rintro ⟨id, r, hs, hk, _, _⟩ hz
    rcases hk with hk | ⟨p, hk⟩
    · exact (no_request_iff h).mp hz id r hs hk
    · exact row_kind_not_push h hs p hk
  · intro hz
    by_contra hne
    apply hz
    rw [no_request_iff h]
    intro id r hs hk
    obtain ⟨v, rfl⟩ := row_of h hs
    exact hne ⟨id, row v, hs, Or.inl hk, rfl, (h.requestsOpen id (row v) hs hk).1⟩

/-! ## Scalars -/

theorem client_spec (r : fictionet_engine_http3.Role) :
    fictionet_engine_http3.client r = ok (decide (role r = Http3Spec.Role.client)) := by
  cases r <;> rfl

theorem elapsed_spec (s : Engine ROWS LOWER UPPER) (span : U64) :
    Http3.elapsed s span = ok (decide (s.last_activity.val + span.val ≤ s.now.val)) := by
  unfold Http3.elapsed
  by_cases hgt : s.last_activity > s.now
  · have := (u64_lt _ _).mp hgt
    simp only [hgt, ↓reduceIte, ok.injEq]
    symm; rw [decide_eq_false_iff_not]; omega
  · have hle : s.now.val ≥ s.last_activity.val := by
      have := (u64_lt s.now s.last_activity).not.mp hgt; omega
    obtain ⟨z, hz, hzv⟩ := u64_sub s.now s.last_activity hle
    simp only [hgt, ↓reduceIte, hz, bind_ok, ok.injEq]
    exact decide_eq_decide.mpr (by rw [u64_le, hzv]; omega)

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
  cases k <;> simp [fictionet_engine_http3.cause_valid, causeValid, fictionet_engine_http3.CODE_BOUND, u64_lt]

/-- A client told to fall back (H3_VERSION_FALLBACK, RFC 9114 section 8.1). -/
def fallbackFlag (r : fictionet_engine_http3.Role) : fictionet_engine_http3.CloseCause → Bool
  | .Application code => decide (role r = Http3Spec.Role.client) && decide (code.val = 0x110)
  | _ => false

theorem asks_fallback_spec (r : fictionet_engine_http3.Role) (k : fictionet_engine_http3.CloseCause) :
    fictionet_engine_http3.asks_fallback r k = ok (fallbackFlag r k) := by
  cases r <;> cases k <;>
    simp [fictionet_engine_http3.asks_fallback, fictionet_engine_http3.is_fallback_code, fallbackFlag,
      role, fictionet_engine_http3.VERSION_FALLBACK, u64_eq]

theorem provider_closed_eq (hc : c.role = role r) (k : fictionet_engine_http3.CloseCause) :
    Http3Engine.providerClosed c a (cause k) = Http3Engine.emit { a with closed := true } []
      ((upper (.Closed k)) :: if fallbackFlag r k then [upper .Fallback] else []) := by
  unfold Http3Engine.providerClosed
  cases k <;> simp [cause, fallbackFlag, upper, hc, Http3Engine.Error.code, Http3Spec.H3Error.code,
    beq_iff_eq]

theorem emit_emit (a : Http3Engine.Connection) (l1 l2 : List Http3Engine.Lower)
    (u1 u2 : List fictionet_engine_http3.Upper) :
    Http3Engine.emit (Http3Engine.emit a l1 (u1.map upper)) l2 (u2.map upper) =
      Http3Engine.emit a (l1 ++ l2) ((u1 ++ u2).map upper) := by
  have floor : ∀ (b : Http3Engine.Connection) (us : List fictionet_engine_http3.Upper),
      Http3Engine.acceptedFloor b (us.map upper) = b.goawayFloor := by
    intro b us
    induction us with
    | nil => rfl
    | cons u rest ih =>
      simp only [Http3Engine.acceptedFloor, List.map_cons, List.filterMap_cons] at ih ⊢
      cases u <;> exact ih
  have floor2 : ∀ (b : Http3Engine.Connection) (u v : List fictionet_engine_http3.Upper),
      Http3Engine.acceptedFloor b (u.map upper ++ v.map upper) = b.goawayFloor := by
    intro b u v; rw [← List.map_append, floor]
  simp [Http3Engine.emit, floor, floor2, List.append_assoc, List.map_append]

/-! ## The events -/

/-- The common shape of a transition that keeps the rows. -/
theorem some_of {e : Http3Engine.Event} {t : fictionet_engine_http3.Transition}
    {ch : fictionet_engine_http3.Charge} {a' : Http3Engine.Connection} (h : Rel c s a)
    (closed : a.closed = false) (ready : Http3Engine.InputReady c a e)
    (core : Http3Engine.CoreStep c a e a') (quiet : a'.closed = false ∨ a'.streams = a.streams)
    (charge : ChargeOf ch a')
    (commit : Output.Bounded (capacity s.config) a' →
      ∃ s', Http3.commit s t = ok s' ∧ s'.config = s.config ∧ Core c s' a') :
    Prepared c s a e (some (t, ch)) := by
  refine ⟨a', step_core h.toCore closed ready core quiet, charge, fun w => ?_⟩
  have b := (within_iff charge).mp w
  obtain ⟨s', hs', hc, hr⟩ := commit b
  exact ⟨s', hs', ⟨hr, by rw [hc]; exact b⟩⟩

theorem none_of {e : Http3Engine.Event} (none_ : ∀ a', ¬ Http3Engine.CoreStep c a e a')
    (notDrain : ∀ l u, e ≠ .drain l u)
    (notReset : ∀ id err, e = .reset id err → ∀ r, a.streams id = some r → r.kind = .request →
      c.role = .server → r.receivingOpen = true → Http3Engine.ProviderStreamId id →
      Http3Engine.ProviderApplicationError err → Http3Engine.ProviderReceiveDirection c.role id → False) :
    Prepared c s a e none :=
  Or.inl (no_step none_ notDrain notReset)

theorem live_tick (h : Rel c s a) (closed : a.closed = false) (now : U64)
    (ready : Http3Engine.InputReady c a (.tick now.val)) :
    ∃ o, Http3.prepare_live s (.Tick now) = ok o ∧ Prepared c s a (.tick now.val) o := by
  simp only [Http3.prepare_live]
  by_cases hlt : now < s.now
  · have := (u64_lt _ _).mp hlt
    refine ⟨none, by simp [hlt], none_of (fun a' hc => ?_) (by simp) (by simp)⟩
    cases hc with
    | tick _ mono => rw [h.now] at mono; omega
  · have hle : a.now ≤ now.val := by rw [h.now]; have := (u64_lt _ _).not.mp hlt; omega
    refine ⟨some (.Tick now, s.charge), by simp [hlt], some_of h closed ready (.tick a now.val hle) (Or.inl closed)
      (charge_same h.toCore rfl rfl rfl rfl) fun _ => ⟨{ s with now := now }, rfl, rfl,
        { h.toCore with now := rfl, unfilled := by unfilled_of h.unfilled }⟩⟩

theorem live_activity (h : Rel c s a) (closed : a.closed = false)
    (ready : Http3Engine.InputReady c a .transportActivity) :
    ∃ o, Http3.prepare_live s .TransportActivity = ok o ∧ Prepared c s a .transportActivity o :=
  ⟨_, rfl, some_of h closed ready (.activity a) (Or.inl closed) (charge_same h.toCore rfl rfl rfl rfl)
    fun _ => ⟨{ s with last_activity := s.now }, rfl, rfl,
      { h.toCore with lastActivity := h.now, unfilled := by unfilled_of h.unfilled }⟩⟩

/-- A connection error as the step: the charge and the commit. -/
theorem error_prepared {e : Http3Engine.Event} (h : Rel c s a) (closed : a.closed = false)
    (ready : Http3Engine.InputReady c a e) (err : fictionet_engine_http3.Error)
    (core : Http3Engine.CoreStep c a e (Http3Engine.connectionError a (error err))) :
    ∃ p, Http3.error s err = ok p ∧ Prepared c s a e (some p) := by
  obtain ⟨ch, hch, hA, hM, hU⟩ := plus_error_spec h
  refine ⟨(.ConnectionError err, ch), by unfold Http3.error; rw [hch, bind_ok], some_of h closed ready core (Or.inr rfl)
    (error_charge h.toCore err ch hA hM hU) fun b => ?_⟩
  obtain ⟨s', hs', hc, hr⟩ := connection_error_core h.toCore err b
  exact ⟨s', by simp only [Http3.commit]; exact hs', hc, hr⟩

theorem live_abort (h : Rel c s a) (closed : a.closed = false)
    (ready : Http3Engine.InputReady c a .abortConnection) :
    ∃ o, Http3.prepare_live s .AbortConnection = ok o ∧ Prepared c s a .abortConnection o := by
  obtain ⟨p, hp, hpre⟩ := error_prepared h closed ready .NoError (.abortConnection a)
  exact ⟨some p, by simp only [Http3.prepare_live, hp, bind_ok], hpre⟩


theorem live_excessive (h : Rel c s a) (closed : a.closed = false)
    (ready : Http3Engine.InputReady c a .excessive) :
    ∃ o, Http3.prepare_live s .Excessive = ok o ∧ Prepared c s a .excessive o := by
  simp only [Http3.prepare_live]
  by_cases hx : s.config.maximum_unknown_bytes < s.unknown_bytes
  · have hv : c.maximumUnknownBytes < a.unknownBytes := by
      rw [h.config.unknownBytes, h.unknownBytes]; exact (u64_lt _ _).mp hx
    obtain ⟨p, hp, hpre⟩ := error_prepared h closed ready .ExcessiveLoad
      (.excessive a (Or.inr hv))
    exact ⟨_, by simp only [hx, ↓reduceIte, hp, bind_ok], hpre⟩
  · refine ⟨none, by simp [hx], none_of (fun a' hc => ?_) (by simp) (by simp)⟩
    cases hc with
    | excessive v =>
      rcases v with ⟨_, hp⟩ | hv
      · rw [h.unfilled.pushIds] at hp; simp at hp
      · rw [h.config.unknownBytes, h.unknownBytes] at hv
        exact hx ((u64_lt _ _).mpr hv)

theorem live_graceful (h : Rel c s a) :
    ∃ o, Http3.prepare_live s .GracefulClose = ok o ∧ Prepared c s a .gracefulClose o := by
  refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp)⟩
  cases hc with
  | gracefulClose sent _ => exact sent h.unfilled.sentGoaway

theorem live_fallback (h : Rel c s a) (closed : a.closed = false)
    (ready : Http3Engine.InputReady c a .serviceUnavailable) :
    ∃ o, Http3.prepare_live s .ServiceUnavailable = ok o ∧ Prepared c s a .serviceUnavailable o := by
  obtain ⟨ch, hch, hA, hM, hU⟩ := plus_upper_spec h 1#u64 (by simp)
  refine ⟨some (.Fallback, ch), by simp only [Http3.prepare_live, hch, bind_ok],
    some_of h closed ready (.fallback a) (Or.inl closed) ⟨?_, ?_, ?_, quiet_of h.toCore rfl rfl⟩ fun b => ?_⟩
  · simp only [Http3Engine.emit, List.append_nil, hA]; exact h.application
  · simp only [Http3Engine.emit, List.append_nil, hM]; exact h.mandatory
  · simp only [Http3Engine.emit, hU, h.upperCharge, List.map_append, List.sum_append]; simp [upper_charge]
  · obtain ⟨s', hs', hc, hr⟩ := notify_core h.toCore .Fallback (by simpa [Http3Engine.emit, upper] using b.2.2.1)
    exact ⟨s', by simp only [Http3.commit]; exact hs', hc, hr⟩

theorem live_origin (h : Rel c s a) (closed : a.closed = false)
    (ready : Http3Engine.InputReady c a .originInvalid) :
    ∃ o, Http3.prepare_live s .OriginInvalid = ok o ∧ Prepared c s a .originInvalid o := by
  obtain ⟨ch, hch, hA, hM, hU⟩ := plus_upper_spec h 1#u64 (by simp)
  have fold : a.pushIds.foldl (Http3Engine.rejectPush c) { a with originUsable := false } =
      { a with originUsable := false } := by rw [h.unfilled.pushIds]; rfl
  refine ⟨some (.OriginInvalid, ch), by simp only [Http3.prepare_live, hch, bind_ok],
    some_of h closed ready (.originInvalid a) (Or.inl (by rw [fold]; exact closed)) ⟨?_, ?_, ?_, quiet_of h.toCore (by rw [fold]; rfl) (by rw [fold]; rfl)⟩
      fun b => ?_⟩
  · simp only [fold, Http3Engine.emit, List.append_nil, hA]; exact h.application
  · simp only [fold, Http3Engine.emit, List.append_nil, hM]; exact h.mandatory
  · simp only [fold, Http3Engine.emit, hU, h.upperCharge, List.map_append, List.sum_append]
    simp [upper_charge]
  · rw [fold] at b
    have h1 : Core c { s with origin_usable := false } { a with originUsable := false } :=
      { h.toCore with originUsable := rfl, unfilled := by unfilled_of h.unfilled }
    obtain ⟨s', hs', hc, hr⟩ := notify_core h1 .NewConnection
      (by simpa [Http3Engine.emit, upper] using b.2.2.1)
    refine ⟨s', by simp only [Http3.commit]; exact hs', hc, ?_⟩
    rw [fold]
    exact hr

theorem live_closed (h : Rel c s a) (closed : a.closed = false) (k : fictionet_engine_http3.CloseCause)
    (ready : Http3Engine.InputReady c a (.transportClosed (cause k))) :
    ∃ o, Http3.prepare_live s (.TransportClosed k) = ok o ∧
      Prepared c s a (.transportClosed (cause k)) o := by
  simp only [Http3.prepare_live, Http3.prepare_closed]
  rw [cause_valid_spec, bind_ok]
  cases hv : causeValid k
  · refine ⟨none, by simp, none_of (fun a' hc => ?_) (by simp) (by simp)⟩
    cases hc with
    | transportClosed _ valid => rw [← causeValid_iff, hv] at valid; cases valid
  · have valid := (causeValid_iff k).mp hv
    have heq := provider_closed_eq (a := a) h.config.role k
    have core := Http3Engine.CoreStep.transportClosed (c := c) a (cause k) valid
    rw [heq] at core
    simp only [↓reduceIte, asks_fallback_spec, bind_ok]
    have h1 : Core c { s with closed := true } { a with closed := true } :=
      { h.toCore with closed := rfl, unfilled := by unfilled_of h.unfilled }
    cases hf : fallbackFlag s.config.role k
    · obtain ⟨ch, hch, hA, hM, hU⟩ := plus_upper_spec h 1#u64 (by simp)
      simp only [hf] at core
      refine ⟨some (.TransportClosed k, ch), by simp only [Bool.false_eq_true, ↓reduceIte, hch, bind_ok],
        some_of h closed ready core (Or.inr rfl) ⟨?_, ?_, ?_, quiet_of h.toCore rfl rfl⟩ fun b => ?_⟩
      · simp only [Http3Engine.emit, List.append_nil, hA]; exact h.application
      · simp only [Http3Engine.emit, List.append_nil, hM]; exact h.mandatory
      · simp only [Http3Engine.emit, hU, h.upperCharge, List.map_append, List.sum_append]
        simp [upper_charge]
      · obtain ⟨s', hs', hc, hr⟩ := notify_core h1 (.Closed k)
          (by simpa [Http3Engine.emit, upper] using b.2.2.1)
        refine ⟨s', ?_, hc, by simpa using hr⟩
        simp only [Http3.commit, asks_fallback_spec, hf, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hs', bind_ok]
    · obtain ⟨ch, hch, hA, hM, hU⟩ := plus_upper_spec h 2#u64 (by simp)
      simp only [hf] at core
      refine ⟨some (.TransportClosed k, ch), by simp only [↓reduceIte, hch, bind_ok],
        some_of h closed ready core (Or.inr rfl) ⟨?_, ?_, ?_, quiet_of h.toCore rfl rfl⟩ fun b => ?_⟩
      · simp only [Http3Engine.emit, List.append_nil, hA]; exact h.application
      · simp only [Http3Engine.emit, List.append_nil, hM]; exact h.mandatory
      · simp only [Http3Engine.emit, hU, h.upperCharge, List.map_append, List.sum_append]
        simp [upper_charge]
      · have b2 := b.2.2.1
        simp only [Http3Engine.emit, List.map_append, List.sum_append] at b2
        obtain ⟨s1, hs1, hc1, hr1⟩ := notify_core h1 (.Closed k)
          (by simp [Http3Engine.emit, upper] at b2 ⊢; omega)
        obtain ⟨s2, hs2, hc2, hr2⟩ := notify_core hr1 .Fallback
          (by rw [hc1]; simp [Http3Engine.emit, upper] at b2 ⊢; omega)
        refine ⟨s2, ?_, by rw [hc2, hc1], ?_⟩
        · simp only [Http3.commit, asks_fallback_spec, hf, bind_ok, ↓reduceIte]
          rw [hs1, bind_ok]
          exact hs2
        · have e := emit_emit { a with closed := true } [] [] [.Closed k] [.Fallback]
          simp only [List.append_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at e
          rw [e] at hr2
          exact hr2

theorem live_keepalive (h : Rel c s a) (closed : a.closed = false)
    (ready : Http3Engine.InputReady c a .keepalive) :
    ∃ o, Http3.prepare_live s .Keepalive = ok o ∧ Prepared c s a .keepalive o := by
  simp only [Http3.prepare_live, Http3.prepare_keepalive]
  obtain ⟨half, hhalf, hhv⟩ := u64_div2 s.config.idle_timeout
  simp only [client_spec, hhalf, elapsed_spec, bind_ok]
  have iff_cond : (role s.config.role = Http3Spec.Role.client ∧ s.messages.val ≠ 0 ∧
      s.last_activity.val + half.val ≤ s.now.val) ↔
      (c.role = .client ∧ (∃ id r, a.streams id = some r ∧ (r.kind = .request ∨ ∃ push, r.kind = .push push) ∧
        r.receiving.complete = false ∧ r.receivingOpen = true) ∧
        a.lastActivity + c.idleTimeoutMilliseconds / 2 ≤ a.now) := by
    rw [awaiting_iff h.toCore, h.config.role, h.lastActivity, h.config.idleTimeout, h.now, hhv]
  by_cases hgo : role s.config.role = Http3Spec.Role.client ∧ s.messages.val ≠ 0 ∧
      s.last_activity.val + half.val ≤ s.now.val
  · obtain ⟨hcl, hm, hdue⟩ := hgo
    have hm' : s.messages > 0#u64 := (u64_lt 0#u64 s.messages).mpr (by simp; omega)
    obtain ⟨hc, hneed, hnear⟩ := iff_cond.mp ⟨hcl, hm, hdue⟩
    obtain ⟨ch, hch, hA, hM, hU⟩ := plus_mandatory_spec h 1#u64 (by simp)
    refine ⟨some (.Keepalive, ch), by simp [hcl, hm', hdue, hch],
      some_of h closed ready (.keepalive a ⟨hc, hneed⟩ hnear) (Or.inl closed) ⟨?_, ?_, ?_, quiet_of h.toCore rfl rfl⟩ fun b => ?_⟩
    · simp only [Http3Engine.emit, app_snoc, hA, h.application]; simp [Output.Mandatory]
    · simp only [Http3Engine.emit, man_snoc, hM, h.mandatory]; simp [Output.Mandatory, Output.lower]
    · simp only [Http3Engine.emit, List.append_nil, hU]; exact h.upperCharge
    · obtain ⟨s', hs', hc', hr⟩ := command_core h.toCore .Keepalive
        ⟨b.1,
         Nat.le_trans (Nat.le_add_right _ _) b.2.1⟩ (fun _ => rfl)
      exact ⟨s', by simp only [Http3.commit]; exact hs', hc', hr⟩
  · have hno : ¬ ((decide (role s.config.role = Http3Spec.Role.client) && decide (s.messages > 0#u64)) &&
        decide (s.last_activity.val + half.val ≤ s.now.val)) = true := by
      intro hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hcl, hm⟩, hdue⟩ := hc
      have := (u64_lt _ _).mp hm
      exact hgo ⟨hcl, by simp at this; omega, hdue⟩
    refine ⟨none, by simp only [hno, Bool.false_eq_true, ↓reduceIte],
      none_of (fun a' hc => ?_) (by simp) (by simp)⟩
    cases hc with
    | keepalive needed near => exact hgo (iff_cond.mpr ⟨needed.1, needed.2, near⟩)

theorem live_idle (h : Rel c s a) (closed : a.closed = false)
    (ready : Http3Engine.InputReady c a .idleClose) :
    ∃ o, Http3.prepare_live s .IdleClose = ok o ∧ Prepared c s a .idleClose o := by
  simp only [Http3.prepare_live, Http3.prepare_idle]
  rw [elapsed_spec, bind_ok]
  have iff_cond : (s.messages.val = 0 ∧ s.last_activity.val + s.config.idle_timeout.val ≤ s.now.val) ↔
      (a.lastActivity + c.idleTimeoutMilliseconds ≤ a.now ∧ Http3Engine.Drained a) := by
    rw [drained_iff h.toCore, h.lastActivity, h.config.idleTimeout, h.now]
    tauto
  by_cases hgo : s.messages.val = 0 ∧ s.last_activity.val + s.config.idle_timeout.val ≤ s.now.val
  · obtain ⟨due, drained⟩ := iff_cond.mp hgo
    have hz : s.messages = 0#u64 := by rw [u64_eq]; exact hgo.1
    have h1 : Core c { s with closed := true } { a with closed := true } :=
      { h.toCore with closed := rfl, unfilled := by unfilled_of h.unfilled }
    have core := Http3Engine.CoreStep.idleClose (c := c) a due drained
    simp only [hz, hgo.2, decide_true, Bool.and_self, ↓reduceIte, client_spec, bind_ok]
    by_cases hcl : role s.config.role = Http3Spec.Role.client
    · have hc : c.role = .client := by rw [h.config.role]; exact hcl
      obtain ⟨ch, hch, hA, hM, hU⟩ := plus_upper_spec h 2#u64 (by simp)
      have e := emit_emit { a with closed := true } [] [] [.Closed .IdleTimeout] [.NewConnection]
      simp only [List.append_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at e
      have ae : Http3Engine.emit { a with closed := true } []
          ([.closed .idleTimeout] ++ if c.role = .client then [.newConnection] else []) =
          Http3Engine.emit { a with closed := true } [] [upper (.Closed .IdleTimeout), upper .NewConnection] := by
        simp [hc, upper, cause]
      rw [ae] at core
      refine ⟨some (.IdleClose, ch), by simp [hcl, hch], some_of h closed ready core (Or.inr rfl) ⟨?_, ?_, ?_, quiet_of h.toCore rfl rfl⟩ fun b => ?_⟩
      · simp only [Http3Engine.emit, List.append_nil, hA]; exact h.application
      · simp only [Http3Engine.emit, List.append_nil, hM]; exact h.mandatory
      · simp only [Http3Engine.emit, hU, h.upperCharge, List.map_append, List.sum_append]
        simp [upper_charge]
      · have b2 := b.2.2.1
        simp only [Http3Engine.emit, List.map_append, List.sum_append] at b2
        obtain ⟨s1, hs1, hc1, hr1⟩ := notify_core h1 (.Closed .IdleTimeout)
          (by simp [Http3Engine.emit, upper] at b2 ⊢; omega)
        obtain ⟨s2, hs2, hc2, hr2⟩ := notify_core hr1 .NewConnection
          (by rw [hc1]; simp [Http3Engine.emit, upper] at b2 ⊢; omega)
        refine ⟨s2, ?_, by rw [hc2, hc1], by rw [e] at hr2; exact hr2⟩
        simp only [Http3.commit]
        simp only [hs1, bind_ok, hc1]
        simp only [client_spec, hcl, decide_true, bind_ok, ↓reduceIte]
        exact hs2
    · have hc : c.role ≠ .client := by rw [h.config.role]; exact hcl
      obtain ⟨ch, hch, hA, hM, hU⟩ := plus_upper_spec h 1#u64 (by simp)
      have ae : Http3Engine.emit { a with closed := true } []
          ([.closed .idleTimeout] ++ if c.role = .client then [.newConnection] else []) =
          Http3Engine.emit { a with closed := true } [] [upper (.Closed .IdleTimeout)] := by
        simp [hc, upper, cause]
      rw [ae] at core
      refine ⟨some (.IdleClose, ch), by simp [hcl, hch], some_of h closed ready core (Or.inr rfl) ⟨?_, ?_, ?_, quiet_of h.toCore rfl rfl⟩ fun b => ?_⟩
      · simp only [Http3Engine.emit, List.append_nil, hA]; exact h.application
      · simp only [Http3Engine.emit, List.append_nil, hM]; exact h.mandatory
      · simp only [Http3Engine.emit, hU, h.upperCharge, List.map_append, List.sum_append]
        simp [upper_charge]
      · obtain ⟨s1, hs1, hc1, hr1⟩ := notify_core h1 (.Closed .IdleTimeout)
          (by simpa [Http3Engine.emit, upper] using b.2.2.1)
        refine ⟨s1, ?_, hc1, hr1⟩
        simp only [Http3.commit]
        simp only [hs1, bind_ok, hc1]
        simp only [client_spec, hcl, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte]
  · have hno : ¬ (decide (s.messages = 0#u64) &&
        decide (s.last_activity.val + s.config.idle_timeout.val ≤ s.now.val)) = true := by
      intro hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hgo ⟨by rw [hc.1]; rfl, hc.2⟩
    refine ⟨none, by simp only [hno, Bool.false_eq_true, ↓reduceIte],
      none_of (fun a' hc => ?_) (by simp) (by simp)⟩
    cases hc with
    | idleClose due drained => exact hgo (iff_cond.mpr ⟨due, drained⟩)

end Http3EngineRefines
