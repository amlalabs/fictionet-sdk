import Http3EngineRefines.Ops

/-! # From a core step to the spec's `Step`, and the shared pieces

`step_core` lifts a `CoreStep` of a live, ready connection to `Step`;
`no_step` turns "no `CoreStep`" into "no `Step`". The charge helpers
`plus_*` and the connection error every closing path shares are here too. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-! ## Closure notifications -/

theorem emit_nil (a : Http3Engine.Connection) : Http3Engine.emit a [] [] = a := by
  simp [Http3Engine.emit, Http3Engine.acceptedFloor]

/-- A spec state whose rows are engine rows, with no client request row,
gets no closure notification. -/
theorem closeNotifications_quiet (c : Http3Engine.Config) (before after : Http3Engine.Connection)
    (rows : ∀ id r, after.streams id = some r → r.tunnel = false)
    (requests : ∀ id r, after.streams id = some r → r.kind = .request → c.role = .server) :
    Http3Engine.closeNotifications c before after = after := by
  have fixed : ∀ (F : Http3Engine.Connection → Nat → Http3Engine.Connection),
      (∀ id, F after id = after) → ∀ ids : List Nat, ids.foldl F after = after := by
    intro F hF ids
    induction ids with
    | nil => rfl
    | cons id rest ih => rw [List.foldl_cons, hF id, ih]
  unfold Http3Engine.closeNotifications
  split
  · apply fixed
    intro id
    dsimp only
    cases hs : after.streams id with
    | none => rfl
    | some r =>
      have ht := rows id r hs
      have hq : ¬ (c.role = .client ∧ r.kind = .request ∧ r.receiving.complete = false ∧
          r.cancellationNotified = false) := by
        rintro ⟨hc, hk, _⟩
        have := requests id r hs hk
        rw [hc] at this
        cases this
      simp only [ht, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      simp only [hq, ↓reduceIte]
      exact emit_nil after
  · rfl

theorem lookup_some {rs : Entries} {id : Nat} {r : Http3Engine.Stream} (hl : lookup rs id = some r) :
    ∃ v, r = row v ∧ ∃ p ∈ rs, p.1.val = id ∧ p.2 = v := by
  unfold lookup at hl
  cases hf : rs.find? (fun p => p.1.val == id) with
  | none => rw [hf] at hl; cases hl
  | some p =>
    rw [hf] at hl
    simp only [Option.map_some, Option.some.injEq] at hl
    refine ⟨p.2, hl.symm, p, List.mem_of_find?_eq_some hf, ?_, rfl⟩
    have := List.find?_some hf
    simpa using this

/-- Every row of a related state has no tunnel. -/
theorem rows_quiet (h : Core c s a) (id : Nat) (r : Http3Engine.Stream)
    (hs : a.streams id = some r) : r.tunnel = false := by
  obtain ⟨rs, _, _, _, hst⟩ := h.rowsHeld
  rw [hst] at hs
  obtain ⟨v, rfl, _⟩ := lookup_some hs
  rfl

/-- A core step of a live connection that is ready for the event, to a
state whose rows are those of `a` or which stays live, is a step of
`Step`. -/
theorem step_core {a' : Http3Engine.Connection} {e : Http3Engine.Event} (h : Core c s a)
    (closed : a.closed = false) (ready : Http3Engine.InputReady c a e)
    (core : Http3Engine.CoreStep c a e a')
    (quiet : a'.closed = false ∨ a'.streams = a.streams) : Http3Engine.Step c a e a' := by
  refine Or.inl ⟨closed, ready, a', a', .core a' core, Or.inl rfl, ?_⟩
  rcases quiet with live | same
  · unfold Http3Engine.closeNotifications
    simp [live]
  · symm
    apply closeNotifications_quiet
    · intro id r hs; rw [same] at hs; exact rows_quiet h id r hs
    · intro id r hs; rw [same] at hs; exact h.clientRequests id r hs

/-- No core step for a non-drain event (and, for a reset, no request row
named) means no step. -/
theorem no_step {e : Http3Engine.Event} (none_ : ∀ a', ¬ Http3Engine.CoreStep c a e a')
    (notDrain : ∀ l u, e ≠ .drain l u)
    (notReset : ∀ id err, e = .reset id err → ∀ r, a.streams id = some r → r.kind = .request →
      c.role = .server → r.receivingOpen = true → Http3Engine.ProviderStreamId id →
      Http3Engine.ProviderApplicationError err → Http3Engine.ProviderReceiveDirection c.role id → False) :
    ¬ ∃ a', Http3Engine.Step c a e a' := by
  rintro ⟨a', step⟩
  rcases step with ⟨_, _, mid, _, result, _, _⟩ | ⟨l, u, he, _⟩
  · cases result with
    | core _ v => exact none_ _ v
    | escalate _ _ _ v => exact none_ _ v
    | errorResponse _ _ _ _ _ _ _ v => exact none_ _ v
    | finalInsteadOfContinue _ _ _ _ _ _ _ v => exact none_ _ v
    | otherOversizedStatus _ _ _ _ _ _ _ v => exact none_ _ v
    | cancelAfterReset id r err input server found request openHalf provider wire direction =>
      exact notReset id err input r found request server openHalf provider wire direction
  · exact notDrain l u he

/-- A closed connection has no step but a drain. -/
theorem closed_no_step {e : Http3Engine.Event} (closed : a.closed = true)
    (notDrain : ∀ l u, e ≠ .drain l u) : ¬ ∃ a', Http3Engine.Step c a e a' := by
  rintro ⟨a', step⟩
  rcases step with ⟨hc, _⟩ | ⟨l, u, he, _⟩
  · rw [closed] at hc; cases hc
  · exact notDrain l u he

/-- An event the connection is not ready for has no step, but a drain. -/
theorem unready_no_step {e : Http3Engine.Event} (unready : ¬ Http3Engine.InputReady c a e)
    (notDrain : ∀ l u, e ≠ .drain l u) : ¬ ∃ a', Http3Engine.Step c a e a' := by
  rintro ⟨a', step⟩
  rcases step with ⟨_, hr, _⟩ | ⟨l, u, he, _⟩
  · exact unready hr
  · exact notDrain l u he

/-! ## Charges -/

/-- No section is retained in a state with the QPACK state of a related
one. -/
theorem quiet_of (h : Core c s a) {a' : Http3Engine.Connection}
    (_hd : a'.deferredControl = a.deferredControl) (hq : a'.qpack = a.qpack) :
    Http3Engine.outstandingStorage a'.qpack.outstanding = 0 := by
  rw [hq, h.unfilled.qpack]
  simp [Http3Engine.outstandingStorage]

theorem charge_same (h : Core c s a) {a' : Http3Engine.Connection} (hl : a'.lower = a.lower)
    (hu : a'.upper = a.upper) (hd : a'.deferredControl = a.deferredControl) (hq : a'.qpack = a.qpack) :
    ChargeOf s.charge a' := by
  rw [ChargeOf, hl, hu, deferred_eq hd hq]
  exact ⟨h.application, h.mandatory, h.upperCharge, quiet_of h hd hq, h.applicationItems, h.upperItems⟩

theorem bounded_lt (h : Rel c s a) :
    s.charge.application.val < 2 ^ 62 ∧ s.charge.mandatory.val < 2 ^ 62 ∧ s.charge.upper.val < 2 ^ 62 := by
  have b := h.bounded
  have := h.fits.capacityLower; have := h.fits.capacityMandatory; have := h.fits.capacityUpper
  unfold Output.Bounded capacity at b
  simp only at b
  rw [h.application, h.mandatory, h.upperCharge]
  have := Nat.le_add_right (Output.mandatoryCharge a.lower) (Output.deferred a)
  omega

/-- The item counts of a reachable state stay below 2^62. -/
theorem items_lt (h : Rel c s a) :
    s.charge.application_items.val < 2 ^ 62 ∧ s.charge.upper_items.val < 2 ^ 62 := by
  have b := h.bounded
  have := h.fits.lowerItems; have := h.fits.upperItems
  unfold Output.Bounded capacity at b
  simp only at b
  rw [h.applicationItems, h.upperItems]
  omega

/-- One command with the owed feedback: the mandatory charge of a queue
replaced by a single mandatory command. -/
theorem one_plus_feedback (h : Rel c s a) :
    ∃ n m, fictionet_core.deque.Deque.impl.len s.feedback = ok n ∧
      1#u64 + UScalar.cast .U64 n = ok m ∧ m.val = 1 + Output.deferred a := by
  obtain ⟨n, hn, hnv⟩ := feedback_len_spec h.toCore
  have := (bounded_lt h).2.1
  have hm := h.mandatory
  obtain ⟨m, hm', hmv⟩ := u64_add 1#u64 (UScalar.cast .U64 n) (by simp only [hnv]; simp; omega)
  exact ⟨n, m, hn, hm', by rw [hmv, hnv]; rfl⟩

/-- The charge after `k` notifications of one unit each: `hU` gives both
the charge and the item count. -/
theorem plus_upper_spec (h : Rel c s a) (k : U64) (hk : k.val ≤ 2) :
    ∃ ch, Http3.plus_upper s k = ok ch ∧
      (ch.application = s.charge.application ∧ ch.application_items = s.charge.application_items) ∧
      ch.mandatory = s.charge.mandatory ∧
      (ch.upper.val = s.charge.upper.val + k.val ∧ ch.upper_items.val = s.charge.upper_items.val + k.val) := by
  have := bounded_lt h
  have := items_lt h
  obtain ⟨z, hz, hzv⟩ := u64_add s.charge.upper k (by omega)
  obtain ⟨y, hy, hyv⟩ := u64_add s.charge.upper_items k (by omega)
  exact ⟨{ s.charge with upper := z, upper_items := y },
    by unfold Http3.plus_upper; rw [hz, bind_ok, hy, bind_ok], ⟨rfl, rfl⟩, rfl, ⟨hzv, hyv⟩⟩

theorem plus_mandatory_spec (h : Rel c s a) (k : U64) (hk : k.val < 2 ^ 63) :
    ∃ ch, Http3.plus_mandatory s k = ok ch ∧
      (ch.application = s.charge.application ∧ ch.application_items = s.charge.application_items) ∧
      ch.mandatory.val = s.charge.mandatory.val + k.val ∧
      (ch.upper = s.charge.upper ∧ ch.upper_items = s.charge.upper_items) := by
  have := bounded_lt h
  obtain ⟨z, hz, hzv⟩ := u64_add s.charge.mandatory k (by omega)
  exact ⟨{ s.charge with mandatory := z }, by unfold Http3.plus_mandatory; rw [hz, bind_ok], ⟨rfl, rfl⟩, hzv,
    ⟨rfl, rfl⟩⟩

/-- The charge after `k` application commands of one unit each. -/
theorem plus_application_spec (h : Rel c s a) (k : U64) (hk : k.val ≤ 1) :
    ∃ ch, Http3.plus_application s k = ok ch ∧
      (ch.application.val = s.charge.application.val + k.val ∧
        ch.application_items.val = s.charge.application_items.val + k.val) ∧
      ch.mandatory = s.charge.mandatory ∧ (ch.upper = s.charge.upper ∧ ch.upper_items = s.charge.upper_items) := by
  have := bounded_lt h
  have := items_lt h
  obtain ⟨z, hz, hzv⟩ := u64_add s.charge.application k (by omega)
  obtain ⟨y, hy, hyv⟩ := u64_add s.charge.application_items k (by omega)
  exact ⟨{ s.charge with application := z, application_items := y },
    by unfold Http3.plus_application; rw [hz, bind_ok, hy, bind_ok], ⟨hzv, hyv⟩, rfl, ⟨rfl, rfl⟩⟩

theorem plus_error_spec (h : Rel c s a) :
    ∃ ch, Http3.plus_error s = ok ch ∧
      (ch.application = s.charge.application ∧ ch.application_items = s.charge.application_items) ∧
      ch.mandatory.val = s.charge.mandatory.val + 1 ∧
      (ch.upper.val = s.charge.upper.val + 1 ∧ ch.upper_items.val = s.charge.upper_items.val + 1) := by
  have := bounded_lt h
  have := items_lt h
  obtain ⟨z, hz, hzv⟩ := u64_add s.charge.mandatory 1#u64 (by simp; omega)
  obtain ⟨y, hy, hyv⟩ := u64_add s.charge.upper 1#u64 (by simp; omega)
  obtain ⟨x, hx, hxv⟩ := u64_add s.charge.upper_items 1#u64 (by simp; omega)
  exact ⟨{ s.charge with mandatory := z, upper := y, upper_items := x },
    by unfold Http3.plus_error; rw [hz, bind_ok, hy, bind_ok, hx, bind_ok],
    ⟨rfl, rfl⟩, by simpa using hzv, ⟨by simpa using hyv, by simpa using hxv⟩⟩

/-! ## Connection errors -/

theorem error_code_spec (e : fictionet_engine_http3.Error) :
    ∃ n : U64, fictionet_engine_http3.Error.code e = ok n ∧ n.val = (error e).code := by
  cases e <;> simp [fictionet_engine_http3.Error.code, error, Http3Engine.Error.code,
    Http3Spec.H3Error.code]

/-- The charge after a connection error: one close command and one
notice. -/
theorem error_charge (h : Core c s a) (e : fictionet_engine_http3.Error) (ch : fictionet_engine_http3.Charge)
    (hA : ch.application = s.charge.application ∧ ch.application_items = s.charge.application_items)
    (hM : ch.mandatory.val = s.charge.mandatory.val + 1)
    (hU : ch.upper.val = s.charge.upper.val + 1 ∧ ch.upper_items.val = s.charge.upper_items.val + 1) :
    ChargeOf ch (Http3Engine.connectionError a (error e)) := by
  refine ⟨?_, ?_, ?_, quiet_of h rfl rfl, ?_, ?_⟩
  · simp only [Http3Engine.connectionError, Http3Engine.emit, app_snoc, hA, h.application]
    simp [Output.Mandatory]
  · have hd : Output.deferred (Http3Engine.connectionError a (error e)) = Output.deferred a :=
      deferred_eq rfl rfl
    rw [hd]
    simp only [Http3Engine.connectionError, Http3Engine.emit, man_snoc, hM, h.mandatory]
    simp [Output.Mandatory, Output.lower]
    omega
  · simp only [Http3Engine.connectionError, Http3Engine.emit, hU, h.upperCharge, List.map_append,
      List.sum_append]
    simp [Output.upper]
  · simp only [Http3Engine.connectionError, Http3Engine.emit, items_snoc, hA, h.applicationItems]
    simp [Output.Mandatory]
  · simp only [Http3Engine.connectionError, Http3Engine.emit, hU, List.length_append]
    simp [h.upperItems]

/-- RFC 9114 section 8: the connection error every closing path shares. -/
theorem connection_error_core (h : Core c s a) (e : fictionet_engine_http3.Error)
    (fit : Output.Bounded (capacity s.config) (Http3Engine.connectionError a (error e))) :
    ∃ s', Http3.connection_error s e = ok s' ∧ s'.config = s.config ∧ Core c s' (Http3Engine.connectionError a (error e)) := by
  have h1 : Core c { s with closed := true } { a with closed := true } :=
    { h with closed := rfl, unfilled := by unfilled_of h.unfilled }
  obtain ⟨fA, fM, fU, _, fAI, fUI⟩ := fit
  have fA' : Output.applicationCharge (a.lower ++ [lower c (.Close e)]) ≤ (capacity s.config).lower := fA
  have fM' : Output.mandatoryCharge (a.lower ++ [lower c (.Close e)]) + Output.deferred a ≤ (capacity s.config).mandatory :=
    fM
  have fAI' : Output.applicationItems (a.lower ++ [lower c (.Close e)]) ≤ (capacity s.config).lowerItems := fAI
  obtain ⟨s1, hs1, hc1, hr1⟩ := command_core h1 (.Close e) ⟨fA', fM', fAI'⟩ (fun _ => rfl)
  obtain ⟨n, hn, hnv⟩ := error_code_spec e
  have fU' : (((Http3Engine.emit { a with closed := true } [lower c (.Close e)] []).upper ++
      [upper (.Closed (.Application n))]).map Output.upper).sum ≤
      (capacity s.config).upper := by
    have := fU
    simp only [Http3Engine.connectionError, Http3Engine.emit] at this
    simpa [Http3Engine.emit, upper, cause, hnv] using this
  have fUI' : ((Http3Engine.emit { a with closed := true } [lower c (.Close e)] []).upper ++
      [upper (.Closed (.Application n))]).length ≤ (capacity s.config).upperItems := by
    have := fUI
    simp only [Http3Engine.connectionError, Http3Engine.emit] at this
    simpa [Http3Engine.emit] using this
  obtain ⟨s2, hs2, hc2, hr2⟩ := notify_core hr1 (.Closed (.Application n)) (by rw [hc1]; exact ⟨fU', fUI'⟩)
  have run : Http3.connection_error s e = ok s2 := by
    unfold Http3.connection_error
    rw [hs1, bind_ok, hn, bind_ok]
    exact hs2
  refine ⟨s2, run, by rw [hc2, hc1], ?_⟩
  have e2 : Http3Engine.emit (Http3Engine.emit { a with closed := true } [lower c (.Close e)] [])
      [] [upper (.Closed (.Application n))] = Http3Engine.connectionError a (error e) := by
    simp only [Http3Engine.emit, Http3Engine.connectionError, List.append_nil, lower, upper,
      cause, hnv]
    rfl
  rw [← e2]
  exact hr2

end Http3EngineRefines
