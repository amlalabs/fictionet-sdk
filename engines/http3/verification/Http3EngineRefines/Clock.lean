import Http3EngineRefines.Feedback

/-! # The clock, closure and the connection-wide events

Both sides of `prepare_live` for `tick`, `transportActivity`, `excessive`,
`abortConnection`, `transportClosed`, `originInvalid`,
`serviceUnavailable`, `keepalive` and `idleClose` (RFC 9114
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

/-- An engine row of a request still receiving, or, unless `recv`, still
sending. -/
abbrev RowOpen (recv : Bool) (v : fictionet_engine_http3.Row) : Prop :=
  kind v.kind = .request ∧ (v.receiving_open = true ∨ (recv = false ∧ v.sending_open = true))

theorem open_request_loop_spec (rs : Entries) (r : fictionet_engine_http3.rows.Rows fictionet_engine_http3.Row ROWS)
    (hr : Http3Rows.Holds r rs) (recv : Bool) (count : Usize) (hc : count.val = rs.length) :
    ∀ n (k : Usize), k.val + n = count.val →
      fictionet_engine_http3.open_request_loop r recv k count =
        ok (decide (∃ p ∈ rs.drop k.val, RowOpen recv p.2)) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    unfold fictionet_engine_http3.open_request_loop
    have : ¬ k < count := by intro h'; have := (UScalar.lt_equiv _ _).mp h'; omega
    simp only [this, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)]
    simp
  | succ n ih =>
    intro k hk
    unfold fictionet_engine_http3.open_request_loop
    have hlt : k < count := (UScalar.lt_equiv _ _).mpr (by omega)
    have hkl : k.val < rs.length := by omega
    simp only [hlt, ↓reduceIte, Http3Rows.get_spec _ r rs hr k hkl, bind_ok, is_request_spec]
    rw [List.drop_eq_getElem_cons hkl]
    by_cases hb : RowOpen recv rs[k.val].2
    · have hd : (decide (kind rs[k.val].2.kind = .request) && (rs[k.val].2.receiving_open ||
          (decide ¬ recv = true) && rs[k.val].2.sending_open)) = true := by
        obtain ⟨h1, h2⟩ := hb
        rcases h2 with h2 | ⟨h2, h3⟩
        · simp [h1, h2]
        · simp [h1, h2, h3]
      rw [hd]
      simp only [↓reduceIte]
      exact congrArg ok (decide_eq_true ⟨rs[k.val], List.mem_cons_self, hb⟩).symm
    · have hd : (decide (kind rs[k.val].2.kind = .request) && (rs[k.val].2.receiving_open ||
          (decide ¬ recv = true) && rs[k.val].2.sending_open)) = false := by
        rw [Bool.eq_false_iff]; intro e
        apply hb
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at e
        obtain ⟨h1, h2⟩ := e
        refine ⟨h1, ?_⟩
        rcases h2 with h2 | ⟨h2, h3⟩
        · exact Or.inl h2
        · exact Or.inr ⟨by simpa using h2, h3⟩
      rw [hd]
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have hk1v' : k1.val = k.val + 1 := by rw [hk1v]; rfl
      rw [hk1, bind_ok, ih k1 (by omega), hk1v']
      congr 1
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨p, hp, hpo⟩
        exact ⟨p, List.mem_cons_of_mem _ (by simpa [List.drop_drop, Nat.add_comm] using hp), hpo⟩
      · rintro ⟨p, hp, hpo⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · exact absurd hpo hb
        · exact ⟨p, by simpa [List.drop_drop, Nat.add_comm] using hp, hpo⟩

/-- The scan finds a request row open as `recv` asks exactly when the spec
state has one. -/
theorem open_request_spec (h : Core c s a) (recv : Bool) :
    ∃ b, fictionet_engine_http3.open_request s.rows recv = ok b ∧ (b = true ↔
      ∃ id r, a.streams id = some r ∧ r.kind = .request ∧
        (r.receivingOpen = true ∨ (recv = false ∧ r.sendingOpen = true))) := by
  obtain ⟨rs, hrs, hnd, hids, hst⟩ := h.rowsHeld
  unfold fictionet_engine_http3.open_request
  rw [Http3Rows.len_spec, bind_ok]
  refine ⟨_, open_request_loop_spec rs s.rows hrs recv s.rows.live hrs.1.1 rs.length 0#usize (by simp [hrs.1.1]), ?_⟩
  rw [decide_eq_true_iff, show (0#usize : Usize).val = 0 from rfl, List.drop_zero]
  constructor
  · rintro ⟨p, hp, hk, ho⟩
    obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hp
    refine ⟨rs[k].1.val, row rs[k].2, by rw [hst]; exact lookup_at rs hnd k hk', by simpa [row] using hk, ?_⟩
    simpa [row] using ho
  · rintro ⟨id, r, hs, hk, ho⟩
    rw [hst] at hs
    obtain ⟨v, rfl, p, hp, _, hpv⟩ := lookup_some hs
    exact ⟨p, hp, by rw [hpv]; simpa [row] using hk, by rw [hpv]; simpa [row] using ho⟩

theorem drained_iff (h : Core c s a) :
    Http3Engine.Drained a ↔ ¬ ∃ id r, a.streams id = some r ∧ r.kind = .request ∧
      (r.receivingOpen = true ∨ (false = false ∧ r.sendingOpen = true)) := by
  constructor
  · rintro ⟨hd, _⟩ ⟨id, r, hs, hk, ho⟩
    have := hd id r hs (Or.inl hk)
    rcases ho with ho | ⟨_, ho⟩
    · rw [this.2] at ho; cases ho
    · rw [this.1] at ho; cases ho
  · intro hn
    refine ⟨fun id r hs hk => ?_, fun push p hp hf => by
      obtain ⟨v, rfl⟩ := pushes_row h hp; exact absurd rfl hf⟩
    rcases hk with hk | ⟨p, hk⟩
    · constructor
      · cases hso : r.sendingOpen
        · rfl
        · exact absurd ⟨id, r, hs, hk, Or.inr ⟨rfl, hso⟩⟩ hn
      · cases hro : r.receivingOpen
        · rfl
        · exact absurd ⟨id, r, hs, hk, Or.inl hro⟩ hn
    · exact absurd hk (row_kind_not_push h hs p)

/-- No row this engine keeps has completed receiving a message. -/
theorem awaiting_iff (h : Core c s a) :
    (∃ id r, a.streams id = some r ∧ (r.kind = .request ∨ ∃ push, r.kind = .push push) ∧
      r.receiving.complete = false ∧ r.receivingOpen = true) ↔
    ∃ id r, a.streams id = some r ∧ r.kind = .request ∧
      (r.receivingOpen = true ∨ (true = false ∧ r.sendingOpen = true)) := by
  constructor
  · rintro ⟨id, r, hs, hk, _, ho⟩
    rcases hk with hk | ⟨p, hk⟩
    · exact ⟨id, r, hs, hk, Or.inl ho⟩
    · exact absurd hk (row_kind_not_push h hs p)
  · rintro ⟨id, r, hs, hk, ho⟩
    rcases ho with ho | ⟨e, _⟩
    · obtain ⟨v, rfl⟩ := row_of h hs
      refine ⟨id, row v, hs, Or.inl hk, ?_, ho⟩
      cases hab : v.receiving_abandoned <;> simp [row, hab]
    · cases e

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
  exact ⟨s', hs', hc, ⟨hr, by rw [hc]; exact b⟩⟩

/-- `some_of` with the successor named. -/
theorem some_to {e : Http3Engine.Event} {t : fictionet_engine_http3.Transition}
    {ch : fictionet_engine_http3.Charge} {a' : Http3Engine.Connection} (h : Rel c s a)
    (closed : a.closed = false) (ready : Http3Engine.InputReady c a e)
    (core : Http3Engine.CoreStep c a e a') (quiet : a'.closed = false ∨ a'.streams = a.streams)
    (charge : ChargeOf ch a')
    (commit : Output.Bounded (capacity s.config) a' →
      ∃ s', Http3.commit s t = ok s' ∧ s'.config = s.config ∧ Core c s' a') :
    PreparedTo c s a e (t, ch) a' := by
  refine ⟨step_core h.toCore closed ready core quiet, charge, fun w => ?_⟩
  have b := (within_iff charge).mp w
  obtain ⟨s', hs', hc, hr⟩ := commit b
  exact ⟨s', hs', hc, ⟨hr, by rw [hc]; exact b⟩⟩

theorem none_of {e : Http3Engine.Event} (none_ : ∀ a', ¬ Http3Engine.CoreStep c a e a')
    (notDrain : ∀ l u, e ≠ .drain l u)
    (notReset : ∀ id err, e = .reset id err → ∀ r, a.streams id = some r → r.kind = .request →
      c.role = .server → r.receivingOpen = true → Http3Engine.ProviderStreamId id →
      Http3Engine.ProviderApplicationError err → Http3Engine.ProviderReceiveDirection c.role id → False) :
    Prepared c s a e none :=
  no_step none_ notDrain notReset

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

/-- `error_prepared` with the successor named: the connection error. -/
theorem error_to {e : Http3Engine.Event} (h : Rel c s a) (closed : a.closed = false)
    (ready : Http3Engine.InputReady c a e) (err : fictionet_engine_http3.Error)
    (core : Http3Engine.CoreStep c a e (Http3Engine.connectionError a (error err))) :
    ∃ p, Http3.error s err = ok p ∧ PreparedTo c s a e p (Http3Engine.connectionError a (error err)) := by
  obtain ⟨ch, hch, hA, hM, hU⟩ := plus_error_spec h
  refine ⟨(.ConnectionError err, ch), by unfold Http3.error; rw [hch, bind_ok], some_to h closed ready core (Or.inr rfl)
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
  obtain ⟨ps, hps, _, hids, _⟩ := h.pushesHeld
  have hlen : (UScalar.cast .U64 s.pushes.live).val = a.pushIds.length := by
    rw [cast_u64_val, hps.1.1, hids, List.length_map]
  have hiff : Http3Engine.Excessive c a ↔
      (role s.config.role = .client ∧ s.config.maximum_remembered_pushes < UScalar.cast .U64 s.pushes.live) ∨
        s.config.maximum_unknown_bytes < s.unknown_bytes := by
    unfold Http3Engine.Excessive
    rw [u64_lt, u64_lt, hlen, ← h.config.role, ← h.config.rememberedPushes, ← h.config.unknownBytes,
      ← h.unknownBytes]
  simp only [Http3.prepare_live, Http3.prepare_excessive, Http3Rows.len_spec, bind_ok, lift, client_spec]
  split
  · rename_i hc
    have hx : Http3Engine.Excessive c a := hiff.mpr (by simpa using hc)
    obtain ⟨p, hp, hpre⟩ := error_prepared h closed ready .ExcessiveLoad (.excessive a hx)
    exact ⟨_, by rw [hp, bind_ok], hpre⟩
  · rename_i hc
    refine ⟨none, rfl, none_of (fun a' hcs => ?_) (by simp) (by simp)⟩
    cases hcs with
    | excessive v => exact hc (by simpa using hiff.mp v)

theorem live_fallback (h : Rel c s a) (closed : a.closed = false)
    (ready : Http3Engine.InputReady c a .serviceUnavailable) :
    ∃ o, Http3.prepare_live s .ServiceUnavailable = ok o ∧ Prepared c s a .serviceUnavailable o := by
  obtain ⟨ch, hch, hA, hM, hU⟩ := plus_upper_spec h 1#u64 (by simp)
  refine ⟨some (.Fallback, ch), by simp only [Http3.prepare_live, hch, bind_ok],
    some_of h closed ready (.fallback a) (Or.inl closed) ⟨?_, ?_, ?_, quiet_of h.toCore rfl rfl, ?_, ?_⟩ fun b => ?_⟩
  · simp only [Http3Engine.emit, List.append_nil, hA]; exact h.application
  · simp only [Http3Engine.emit, List.append_nil, hM]; exact h.mandatory
  · simp only [Http3Engine.emit, hU, h.upperCharge, List.map_append, List.sum_append]; simp [upper_charge]
  · simp only [Http3Engine.emit, List.append_nil, hA]; exact h.applicationItems
  · simp only [Http3Engine.emit, hU, List.length_append]; simp [h.upperItems]
  · obtain ⟨s', hs', hc, hr⟩ := notify_core h.toCore .Fallback ⟨by simpa [Http3Engine.emit, upper] using b.2.2.1, by simpa [Http3Engine.emit] using b.2.2.2.2.2⟩
    exact ⟨s', by simp only [Http3.commit]; exact hs', hc, hr⟩

theorem live_origin (h : Rel c s a) (closed : a.closed = false)
    (ready : Http3Engine.InputReady c a .originInvalid) :
    ∃ o, Http3.prepare_live s .OriginInvalid = ok o ∧ Prepared c s a .originInvalid o := by
  obtain ⟨ch, hch, hA, hM, hU⟩ := plus_upper_spec h 1#u64 (by simp)
  have fold : a.pushIds.foldl (Http3Engine.rejectPush c) { a with originUsable := false } =
      { a with originUsable := false } :=
    fold_rejectPush_quiet (c := c) { a with originUsable := false }
      (fun id p hp => pushes_quiet h.toCore id p hp) a.pushIds
  refine ⟨some (.OriginInvalid, ch), by simp only [Http3.prepare_live, hch, bind_ok],
    some_of h closed ready (.originInvalid a) (Or.inl (by rw [fold]; exact closed)) ⟨?_, ?_, ?_, quiet_of h.toCore (by rw [fold]; rfl) (by rw [fold]; rfl), ?_, ?_⟩
      fun b => ?_⟩
  · simp only [fold, Http3Engine.emit, List.append_nil, hA]; exact h.application
  · simp only [fold, Http3Engine.emit, List.append_nil, hM]; exact h.mandatory
  · simp only [fold, Http3Engine.emit, hU, h.upperCharge, List.map_append, List.sum_append]
    simp [upper_charge]
  · simp only [fold, Http3Engine.emit, List.append_nil, hA]; exact h.applicationItems
  · simp only [fold, Http3Engine.emit, hU, List.length_append]; simp [h.upperItems]
  · rw [fold] at b
    have h1 : Core c { s with origin_usable := false } { a with originUsable := false } :=
      { h.toCore with originUsable := rfl, unfilled := by unfilled_of h.unfilled }
    obtain ⟨s', hs', hc, hr⟩ := notify_core h1 .NewConnection
      ⟨by simpa [Http3Engine.emit, upper] using b.2.2.1, by simpa [Http3Engine.emit] using b.2.2.2.2.2⟩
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
        some_of h closed ready core (Or.inr rfl) ⟨?_, ?_, ?_, quiet_of h.toCore rfl rfl, ?_, ?_⟩ fun b => ?_⟩
      · simp only [Http3Engine.emit, List.append_nil, hA]; exact h.application
      · simp only [Http3Engine.emit, List.append_nil, hM]; exact h.mandatory
      · simp only [Http3Engine.emit, hU, h.upperCharge, List.map_append, List.sum_append]
        simp [upper_charge]
      · simp only [Http3Engine.emit, List.append_nil, hA]; exact h.applicationItems
      · simp only [Http3Engine.emit, hU, List.length_append]; simp [h.upperItems]
      · obtain ⟨s', hs', hc, hr⟩ := notify_core h1 (.Closed k)
          ⟨by simpa [Http3Engine.emit, upper] using b.2.2.1, by simpa [Http3Engine.emit] using b.2.2.2.2.2⟩
        refine ⟨s', ?_, hc, by simpa using hr⟩
        simp only [Http3.commit, asks_fallback_spec, hf, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hs', bind_ok]
    · obtain ⟨ch, hch, hA, hM, hU⟩ := plus_upper_spec h 2#u64 (by simp)
      simp only [hf] at core
      refine ⟨some (.TransportClosed k, ch), by simp only [↓reduceIte, hch, bind_ok],
        some_of h closed ready core (Or.inr rfl) ⟨?_, ?_, ?_, quiet_of h.toCore rfl rfl, ?_, ?_⟩ fun b => ?_⟩
      · simp only [Http3Engine.emit, List.append_nil, hA]; exact h.application
      · simp only [Http3Engine.emit, List.append_nil, hM]; exact h.mandatory
      · simp only [Http3Engine.emit, hU, h.upperCharge, List.map_append, List.sum_append]
        simp [upper_charge]
      · simp only [Http3Engine.emit, List.append_nil, hA]; exact h.applicationItems
      · simp only [Http3Engine.emit, hU, List.length_append]; simp [h.upperItems]
      · have b2 := b.2.2.1
        have b3 := b.2.2.2.2.2
        simp only [Http3Engine.emit, List.map_append, List.sum_append] at b2
        obtain ⟨s1, hs1, hc1, hr1⟩ := notify_core h1 (.Closed k)
          ⟨by simp [Http3Engine.emit, upper] at b2 ⊢; omega, by simp [Http3Engine.emit] at b3 ⊢; omega⟩
        obtain ⟨s2, hs2, hc2, hr2⟩ := notify_core hr1 .Fallback
          (by rw [hc1]; exact ⟨by simp [Http3Engine.emit, upper] at b2 ⊢; omega, by simp [Http3Engine.emit] at b3 ⊢; omega⟩)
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
  simp only [Http3.prepare_live, Http3.prepare_keepalive, client_spec, bind_ok]
  have none_step : (¬ (c.role = .client ∧ (∃ id r, a.streams id = some r ∧
      (r.kind = .request ∨ ∃ push, r.kind = .push push) ∧ r.receiving.complete = false ∧
        r.receivingOpen = true) ∧ a.lastActivity + c.idleTimeoutMilliseconds / 2 ≤ a.now)) →
      Prepared c s a .keepalive none := fun hno =>
    none_of (fun a' hc => by cases hc with | keepalive needed near => exact hno ⟨needed.1, needed.2, near⟩)
      (by simp) (by simp)
  by_cases hcl : role s.config.role = Http3Spec.Role.client
  swap
  · simp only [hcl, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨none, rfl, none_step fun hg => hcl (by rw [← h.config.role]; exact hg.1)⟩
  have hc : c.role = .client := by rw [h.config.role]; exact hcl
  simp only [hcl, decide_true, ↓reduceIte]
  obtain ⟨half, hhalf, hhv⟩ := u64_div2 s.config.idle_timeout
  rw [hhalf, bind_ok, elapsed_spec, bind_ok]
  have near_iff : s.last_activity.val + half.val ≤ s.now.val ↔
      a.lastActivity + c.idleTimeoutMilliseconds / 2 ≤ a.now := by
    rw [h.lastActivity, h.config.idleTimeout, h.now, hhv]
  by_cases hnear : s.last_activity.val + half.val ≤ s.now.val
  swap
  · simp only [hnear, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨none, rfl, none_step fun hg => hnear (near_iff.mpr hg.2.2)⟩
  simp only [hnear, decide_true, ↓reduceIte]
  obtain ⟨b, hb, hbi⟩ := open_request_spec h.toCore true
  rw [hb, bind_ok]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨none, rfl, none_step fun hg => by
      have := hbi.mpr ((awaiting_iff h.toCore).mp hg.2.1); cases this⟩
  · simp only [↓reduceIte]
    have hneed := (awaiting_iff h.toCore).mpr (hbi.mp rfl)
    obtain ⟨ch, hch, hA, hM, hU⟩ := plus_mandatory_spec h 1#u64 (by simp)
    refine ⟨some (.Keepalive, ch), by simp [hch],
      some_of h closed ready (.keepalive a ⟨hc, hneed⟩ (near_iff.mp hnear)) (Or.inl closed)
        ⟨?_, ?_, ?_, quiet_of h.toCore rfl rfl, ?_, ?_⟩ fun b => ?_⟩
    · simp only [Http3Engine.emit, app_snoc, hA, h.application]; simp [Output.Mandatory]
    · have hd : Output.deferred (Http3Engine.emit a [.keepalive] []) = Output.deferred a := deferred_eq rfl rfl
      rw [hd]
      simp only [Http3Engine.emit, man_snoc, hM, h.mandatory]; simp [Output.Mandatory, Output.lower]; omega
    · simp only [Http3Engine.emit, List.append_nil, hU]; exact h.upperCharge
    · simp only [Http3Engine.emit, items_snoc, hA, h.applicationItems]; simp [Output.Mandatory]
    · simp only [Http3Engine.emit, List.append_nil, hU]; exact h.upperItems
    · obtain ⟨s', hs', hc', hr⟩ := command_core h.toCore .Keepalive ⟨b.1, b.2.1, b.2.2.2.2.1⟩ (fun _ => rfl)
      exact ⟨s', by simp only [Http3.commit]; exact hs', hc', hr⟩

theorem live_idle (h : Rel c s a) (closed : a.closed = false)
    (ready : Http3Engine.InputReady c a .idleClose) :
    ∃ o, Http3.prepare_live s .IdleClose = ok o ∧ Prepared c s a .idleClose o := by
  simp only [Http3.prepare_live, Http3.prepare_idle]
  rw [elapsed_spec, bind_ok]
  have due_iff : s.last_activity.val + s.config.idle_timeout.val ≤ s.now.val ↔
      a.lastActivity + c.idleTimeoutMilliseconds ≤ a.now := by
    rw [h.lastActivity, h.config.idleTimeout, h.now]
  by_cases hdue : s.last_activity.val + s.config.idle_timeout.val ≤ s.now.val
  swap
  · simp only [hdue, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp)⟩
    cases hc with
    | idleClose due drained => exact hdue (due_iff.mpr due)
  simp only [hdue, decide_true, ↓reduceIte]
  obtain ⟨b, hb, hbi⟩ := open_request_spec h.toCore false
  rw [hb, bind_ok]
  cases b
  swap
  · simp only [↓reduceIte]
    refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp)⟩
    cases hc with
    | idleClose due drained => exact (drained_iff h.toCore).mp drained (hbi.mp rfl)
  simp only [Bool.false_eq_true, ↓reduceIte]
  have due := due_iff.mp hdue
  have drained : Http3Engine.Drained a :=
    (drained_iff h.toCore).mpr fun hx => by have := hbi.mpr hx; cases this
  have h1 : Core c { s with closed := true } { a with closed := true } :=
    { h.toCore with closed := rfl, unfilled := by unfilled_of h.unfilled }
  have core := Http3Engine.CoreStep.idleClose (c := c) a due drained
  simp only [client_spec, bind_ok]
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
    refine ⟨some (.IdleClose, ch), by simp [hcl, hch], some_of h closed ready core (Or.inr rfl) ⟨?_, ?_, ?_, quiet_of h.toCore rfl rfl, ?_, ?_⟩ fun b => ?_⟩
    · simp only [Http3Engine.emit, List.append_nil, hA]; exact h.application
    · simp only [Http3Engine.emit, List.append_nil, hM]; exact h.mandatory
    · simp only [Http3Engine.emit, hU, h.upperCharge, List.map_append, List.sum_append]
      simp [upper_charge]
    · simp only [Http3Engine.emit, List.append_nil, hA]; exact h.applicationItems
    · simp only [Http3Engine.emit, hU, List.length_append]; simp [h.upperItems]
    · have b2 := b.2.2.1
      have b3 := b.2.2.2.2.2
      simp only [Http3Engine.emit, List.map_append, List.sum_append] at b2
      obtain ⟨s1, hs1, hc1, hr1⟩ := notify_core h1 (.Closed .IdleTimeout)
        ⟨by simp [Http3Engine.emit, upper] at b2 ⊢; omega, by simp [Http3Engine.emit] at b3 ⊢; omega⟩
      obtain ⟨s2, hs2, hc2, hr2⟩ := notify_core hr1 .NewConnection
        (by rw [hc1]; exact ⟨by simp [Http3Engine.emit, upper] at b2 ⊢; omega, by simp [Http3Engine.emit] at b3 ⊢; omega⟩)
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
    refine ⟨some (.IdleClose, ch), by simp [hcl, hch], some_of h closed ready core (Or.inr rfl) ⟨?_, ?_, ?_, quiet_of h.toCore rfl rfl, ?_, ?_⟩ fun b => ?_⟩
    · simp only [Http3Engine.emit, List.append_nil, hA]; exact h.application
    · simp only [Http3Engine.emit, List.append_nil, hM]; exact h.mandatory
    · simp only [Http3Engine.emit, hU, h.upperCharge, List.map_append, List.sum_append]
      simp [upper_charge]
    · simp only [Http3Engine.emit, List.append_nil, hA]; exact h.applicationItems
    · simp only [Http3Engine.emit, hU, List.length_append]; simp [h.upperItems]
    · obtain ⟨s1, hs1, hc1, hr1⟩ := notify_core h1 (.Closed .IdleTimeout)
        ⟨by simpa [Http3Engine.emit, upper] using b.2.2.1, by simpa [Http3Engine.emit] using b.2.2.2.2.2⟩
      refine ⟨s1, ?_, hc1, hr1⟩
      simp only [Http3.commit]
      simp only [hs1, bind_ok, hc1]
      simp only [client_spec, hcl, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte]
end Http3EngineRefines
