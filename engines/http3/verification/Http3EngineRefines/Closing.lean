import Http3EngineRefines.Ops
import Http3EngineRefines.Constants

/-! # Time, activity and connection closure

The translated transitions that change no row: `tick`, transport activity,
the connection error every closing path shares, abort, provider closure,
idle closure, keepalive, excessive load, origin invalidation and service
fallback. Each theorem holds for every engine state related to a spec
state and every input: an accepted event is the spec's `CoreStep`, to a
state related to the result; a refused event leaves the engine as it was. -/

open Aeneas Aeneas.Std Result
open TableProofs (ok_of_spec)
open fictionet_engine_http3 (Http3)

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize}

/-- What a translated transition gives for spec event `e`: on `true` a spec
core step to a state related to the result, on `false` the engine as it
was. -/
def Took (c : Http3Engine.Config) (s : Engine ROWS LOWER UPPER) (a : Http3Engine.Connection)
    (e : Http3Engine.Event) (b : Bool) (s' : Engine ROWS LOWER UPPER) : Prop :=
  (b = true → ∃ a', Http3Engine.CoreStep c a e a' ∧ Rel c s' a') ∧ (b = false → s' = s)

theorem took_refused {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
    {a : Http3Engine.Connection} {e : Http3Engine.Event} : Took c s a e false s :=
  ⟨fun h => absurd h (by decide), fun _ => rfl⟩

theorem took_step {c : Http3Engine.Config} {s s' : Engine ROWS LOWER UPPER}
    {a a' : Http3Engine.Connection} {e : Http3Engine.Event} (step : Http3Engine.CoreStep c a e a')
    (rel : Rel c s' a') : Took c s a e true s' :=
  ⟨fun _ => ⟨a', step, rel⟩, fun h => absurd h (by decide)⟩

theorem lower_length {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
    {a : Http3Engine.Connection} (h : Rel c s a) :
    ∃ xs, Http3DequeProofs.Holds s.lower xs ∧ a.lower = xs.map (lower c) ∧
      xs.length = a.lower.length := by
  obtain ⟨xs, hx, ha⟩ := h.lowerHeld
  exact ⟨xs, hx, ha, by rw [ha, List.length_map]⟩

theorem upper_length {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
    {a : Http3Engine.Connection} (h : Rel c s a) :
    ∃ ys, QueueProofs.Holds s.upper ys ∧ a.upper = ys.map upper ∧
      ys.length = a.upper.length := by
  obtain ⟨ys, hy, ha⟩ := h.upperHeld
  exact ⟨ys, hy, ha, by rw [ha, List.length_map]⟩

/-! ## Scalars -/

theorem u64_add (x y : U64) (h : x.val + y.val < 2 ^ 64) :
    ∃ z : U64, x + y = ok z ∧ z.val = x.val + y.val :=
  ok_of_spec (UScalar.add_spec (by scalar_tac))

theorem u64_sub (x y : U64) (h : y.val ≤ x.val) :
    ∃ z : U64, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hv, _⟩ := ok_of_spec (UScalar.sub_spec (x := x) (y := y) h)
  exact ⟨z, hz, hv⟩

theorem u64_rem4 (x : U64) : ∃ z : U64, x % 4#u64 = ok z ∧ z.val = x.val % 4 := by
  obtain ⟨z, hz, hv⟩ := ok_of_spec (UScalar.rem_spec x (y := 4#u64) (by simp))
  exact ⟨z, hz, by rw [hv]; rfl⟩

theorem u64_rem2 (x : U64) : ∃ z : U64, x % 2#u64 = ok z ∧ z.val = x.val % 2 := by
  obtain ⟨z, hz, hv⟩ := ok_of_spec (UScalar.rem_spec x (y := 2#u64) (by simp))
  exact ⟨z, hz, by rw [hv]; rfl⟩

theorem u64_div2 (x : U64) : ∃ z : U64, x / 2#u64 = ok z ∧ z.val = x.val / 2 := by
  obtain ⟨z, hz, hv⟩ := UScalar.div_spec x (y := 2#u64) (by simp)
  exact ⟨z, hz, by rw [hv]; rfl⟩

theorem max_val : (core.num.U64.MAX : U64).val = 2 ^ 64 - 1 := by
  simp [core.num.U64.MAX, U64.rMax]

theorem u64_val_lt (x : U64) : x.val < 2 ^ 64 := by have := x.hmax; scalar_tac

/-- The notifications this engine queues never accept a request or push
for the GOAWAY boundary. -/
@[simp] theorem accepted_upper (a : Http3Engine.Connection) (u : fictionet_engine_http3.Upper) :
    Http3Engine.acceptedIdentifier a (upper u) = none := by
  cases u <;> rfl

@[simp] theorem accepted_closed (a : Http3Engine.Connection) (k : Http3Stream.CloseCause) :
    Http3Engine.acceptedIdentifier a (.closed k) = none := rfl
@[simp] theorem accepted_fallback (a : Http3Engine.Connection) :
    Http3Engine.acceptedIdentifier a .fallback = none := rfl
@[simp] theorem accepted_newConnection (a : Http3Engine.Connection) :
    Http3Engine.acceptedIdentifier a .newConnection = none := rfl
@[simp] theorem accepted_allocated (a : Http3Engine.Connection) r n :
    Http3Engine.acceptedIdentifier a (.allocated r n) = none := rfl
@[simp] theorem accepted_allocationFailed (a : Http3Engine.Connection) r f :
    Http3Engine.acceptedIdentifier a (.allocationFailed r f) = none := rfl

@[simp] theorem floor_upper (a : Http3Engine.Connection) (us : List fictionet_engine_http3.Upper) :
    Http3Engine.acceptedFloor a (us.map upper) = a.goawayFloor := by
  induction us with
  | nil => rfl
  | cons u rest ih =>
    simp only [Http3Engine.acceptedFloor, List.map_cons, List.filterMap_cons, accepted_upper] at ih ⊢
    exact ih

theorem u64_lt (x y : U64) : (x < y) ↔ x.val < y.val := UScalar.lt_equiv x y
theorem u64_le (x y : U64) : (x ≤ y) ↔ x.val ≤ y.val := UScalar.le_equiv x y
theorem u64_eq (x y : U64) : (x = y) ↔ x.val = y.val :=
  ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩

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

/-! ## Rows, as the spec reads them -/

theorem streams_mem {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
    {a : Http3Engine.Connection} (h : Rel c s a) {id : Nat} {r : Http3Engine.Stream}
    (hs : a.streams id = some r) : id ∈ a.streamIds := by
  rw [h.streamIds.mem_iff, mem_keysOf_iff_lookup h.distinct]
  intro hl
  rw [h.streams id, hl] at hs
  cases hs

theorem row_kind_not_push {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
    {a : Http3Engine.Connection} (h : Rel c s a) {id : Nat} {r : Http3Engine.Stream}
    (hs : a.streams id = some r) (p : Nat) : r.kind ≠ .push p := by
  rw [h.streams id] at hs
  cases hl : lookup s.rows.rows.val id with
  | none => rw [hl] at hs; cases hs
  | some v =>
    rw [hl] at hs
    simp only [Option.map_some, Option.some.injEq] at hs
    subst hs
    cases hk : v.kind <;> simp [row, kind, hk]

theorem row_fields {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
    {a : Http3Engine.Connection} (h : Rel c s a) {id : Nat} {r : Http3Engine.Stream}
    (hs : a.streams id = some r) :
    r.receiving.complete = false ∧ r.pending = [] ∧ r.tunnel = false ∧
      r.cancellationNotified = false := by
  rw [h.streams id] at hs
  cases hl : lookup s.rows.rows.val id with
  | none => rw [hl] at hs; cases hs
  | some v =>
    rw [hl] at hs
    simp only [Option.map_some, Option.some.injEq] at hs
    subst hs
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- No request row is in the spec state exactly when the engine counts none. -/
theorem no_request_iff {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
    {a : Http3Engine.Connection} (h : Rel c s a) :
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

/-- With no request row, admitted exchanges are drained. -/
theorem drained_of_none {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
    {a : Http3Engine.Connection} (h : Rel c s a) (hz : s.messages.val = 0) : Http3Engine.Drained a := by
  refine ⟨fun id r hs hk => ?_, fun push p hp => by rw [h.pushes push] at hp; cases hp⟩
  rcases hk with hk | ⟨p, hk⟩
  · exact absurd hk ((no_request_iff h).mp hz id r hs)
  · exact absurd hk (row_kind_not_push h hs p)

/-- A request row is never drained: it still receives. -/
theorem not_drained_of_some {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
    {a : Http3Engine.Connection} (h : Rel c s a) (hz : s.messages.val ≠ 0) :
    ∃ id r, a.streams id = some r ∧ r.kind = .request ∧ r.receiving.complete = false ∧
      r.receivingOpen = true := by
  by_contra hne
  apply hz
  rw [no_request_iff h]
  intro id r hs hk
  exact hne ⟨id, r, hs, hk, (row_fields h hs).1, (h.requestsOpen id r hs hk).1⟩

/-! ## One notification, one command -/

/-- A notification queued: the spec's `emit` with no command. -/
theorem notify_rel {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
    {a : Http3Engine.Connection} (h : Rel c s a) (room : a.upper.length < UPPER.val)
    (u : fictionet_engine_http3.Upper) :
    ∃ q, Http3.notify s u = ok { s with upper := q } ∧
      Rel c { s with upper := q } (Http3Engine.emit a [] [upper u]) := by
  obtain ⟨ys, hys, hya, hyl⟩ := upper_length h
  obtain ⟨q, hq, hqh⟩ := notify_ok s ys hys (by omega) u
  refine ⟨q, hq, { h with
    lowerHeld := by obtain ⟨xs, hx, ha⟩ := h.lowerHeld; exact ⟨xs, hx, by simp [Http3Engine.emit, ha]⟩
    upperHeld := ⟨ys ++ [u], hqh, by simp [Http3Engine.emit, hya]⟩
    barriers := by
      intro hr out hout
      simp only [Http3Engine.emit, List.append_nil] at hout
      exact h.barriers hr out hout }⟩

/-- A command queued after the others: the spec's `emit` with no
notification. -/
theorem command_rel {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
    {a : Http3Engine.Connection} (h : Rel c s a) (room : a.lower.length < LOWER.val)
    (o : fictionet_engine_http3.Lower) (plain : (lower c o).epochBarrier = false) :
    ∃ d, Http3.command s o = ok { s with lower := d } ∧
      Rel c { s with lower := d } (Http3Engine.emit a [lower c o] []) := by
  obtain ⟨xs, hxs, hxa, hxl⟩ := lower_length h
  obtain ⟨d, hd, hdh⟩ := command_ok s xs hxs (by omega) o
  refine ⟨d, hd, { h with
    lowerHeld := ⟨xs ++ [o], hdh, by simp [Http3Engine.emit, hxa]⟩
    upperHeld := by obtain ⟨ys, hy, ha⟩ := h.upperHeld; exact ⟨ys, hy, by simp [Http3Engine.emit, ha]⟩
    barriers := by
      intro hr out hout
      simp only [Http3Engine.emit, List.mem_append, List.mem_singleton] at hout
      rcases hout with hout | hout
      · exact h.barriers hr out hout
      · rw [hout]; exact plain }⟩

/-- RFC 9114 section 8: the connection error every closing path shares. -/
theorem connection_error_rel {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
    {a : Http3Engine.Connection} (h : Rel c s a) (roomL : a.lower.length < LOWER.val)
    (roomU : a.upper.length < UPPER.val)
    (e : fictionet_engine_http3.Error) :
    ∃ s', Http3.connection_error s e = ok s' ∧
      Rel c s' (Http3Engine.connectionError a (error e)) := by
  have h1 : Rel c { s with closed := true } { a with closed := true } := { h with closed := rfl }
  obtain ⟨s1, hs1, hr1⟩ := command_rel h1 roomL (.Close e) rfl
  obtain ⟨n, hn, hnv⟩ := error_code_spec e
  obtain ⟨s2, hs2, hr2⟩ := notify_rel hr1
    (by simpa [Http3Engine.emit] using roomU) (.Closed (.Application n))
  have run : Http3.connection_error s e =
      ok { { { s with closed := true } with lower := s1 } with upper := s2 } := by
    unfold Http3.connection_error
    rw [hs1]
    simp only [bind_ok, hn]
    exact hs2
  refine ⟨_, run, ?_⟩
  have e2 : Http3Engine.emit (Http3Engine.emit { a with closed := true } [lower c (.Close e)] [])
      [] [upper (.Closed (.Application n))] = Http3Engine.connectionError a (error e) := by
    simp only [Http3Engine.emit, Http3Engine.connectionError, List.append_nil, lower, upper,
      cause, hnv]
    rfl
  rw [← e2]
  exact hr2

end Http3EngineRefines
