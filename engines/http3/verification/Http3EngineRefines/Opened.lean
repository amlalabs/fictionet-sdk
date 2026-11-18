import Http3EngineRefines.Allocate

/-! # Answers to stream requests

An application stream's request completes (`CoreStep.allocated`) or fails
(`allocationFailed`), a critical stream's request fails (`openFailed`), and
an unused allocation is returned (`abandonAllocation`). RFC 9000 sections
2.1 and 4.6; RFC 9114 sections 5.3, 5.4, 6.1 and 6.2. -/

open Aeneas Aeneas.Std Result
open TableProofs (Distinct)
open fictionet_engine_http3 (Http3)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

theorem slot_eq (o : Option U64) (x : Option Nat) (h : x = o.map (·.val)) (w : U64)
    (hs : o.map (·.val) = some w.val) : x = some w.val := by
  rw [h, hs]

/-- `CoreStep.abandonAllocation`: an unclaimed stream is reset and its
slot freed. -/
theorem abandon_took (h : Rel c s a) (room : a.lower.length < LOWER.val)
    (d : fictionet_engine_http3.Direction) (w : U64) :
    ∃ b s', Http3.abandon_allocation s d w = ok (b, s') ∧
      Took c s a (.abandonAllocation (direction d) w.val) b s' := by
  unfold Http3.abandon_allocation
  simp only [absent_spec s h.distinct, bind_ok]
  have hl : ∀ hl : (lookup s.rows.rows.val w.val).isNone = true, a.streams w.val = none := by
    intro hn; rw [h.streams]; cases hlk : lookup s.rows.rows.val w.val
    · rfl
    · rw [hlk] at hn; cases hn
  cases d with
  | Bidi =>
    simp only [Http3.available, holds_stream_spec, bind_ok]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hav, habs⟩ := hc
      have valid : Http3Engine.Allocated a .bidi w.val :=
        ⟨slot_eq _ _ h.availableBidi w hav, hl habs⟩
      have h0 : Rel c { s with available_bidi := none } { a with availableBidi := none } :=
        { h with availableBidi := rfl }
      obtain ⟨dq, hdq, hr⟩ := command_rel h0 room (.Reset w .NoError) rfl
      refine ⟨true, { { s with available_bidi := none } with lower := dq }, ?_,
        took_step (.abandonAllocation a .bidi w.val valid) ?_⟩
      · simp only [Http3.clear_available, bind_ok]
        rw [hdq]; simp
      · convert hr using 2
        simp [Http3Engine.abandonAllocation, Http3Engine.allocationComplete, Http3Engine.allocationFailed,
          Http3Engine.startupFailed, request, direction, failure, lower, upper, error, cause]
    · exact ⟨false, s, rfl, took_refused⟩
  | Uni =>
    simp only [Http3.available, holds_stream_spec, bind_ok]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hav, habs⟩ := hc
      have valid : Http3Engine.Allocated a .uni w.val :=
        ⟨slot_eq _ _ h.availableUni w hav, hl habs⟩
      have h0 : Rel c { s with available_uni := none } { a with availableUni := none } :=
        { h with availableUni := rfl }
      obtain ⟨dq, hdq, hr⟩ := command_rel h0 room (.Reset w .NoError) rfl
      refine ⟨true, { { s with available_uni := none } with lower := dq }, ?_,
        took_step (.abandonAllocation a .uni w.val valid) ?_⟩
      · simp only [Http3.clear_available, bind_ok]
        rw [hdq]; simp
      · convert hr using 2
        simp [Http3Engine.abandonAllocation, Http3Engine.allocationComplete, Http3Engine.allocationFailed,
          Http3Engine.startupFailed, request, direction, failure, lower, upper, error, cause]
    · exact ⟨false, s, rfl, took_refused⟩

/-- The low two bits of a local stream of each direction. -/
theorem base_spec (h : Rel c s a) :
    (if decide (role s.config.role = Http3Spec.Role.client) = true then (ok 0#u64 : Result U64)
      else ok 1#u64) = ok (if c.role = .client then 0#u64 else 1#u64) := by
  rw [h.config.role]; split <;> simp_all

theorem low_bits (c : Http3Engine.Config) (d : fictionet_engine_http3.Direction) :
    ∃ z : U64, (if c.role = .client then 0#u64 else 1#u64) + (if d matches .Uni then 2#u64 else 0#u64)
        = ok z ∧
      z.val = (if c.role = .client then 0 else 1) + (if direction d = .uni then 2 else 0) := by
  obtain ⟨z, hz, hzv⟩ := u64_add (if c.role = .client then 0#u64 else 1#u64)
    (if d matches .Uni then 2#u64 else 0#u64) (by split <;> cases d <;> simp)
  refine ⟨z, hz, ?_⟩
  rw [hzv]
  split <;> cases d <;> simp [direction]

theorem uni_offset_spec (d : fictionet_engine_http3.Direction) :
    fictionet_engine_http3.uni_offset d = ok (if d matches .Uni then 2#u64 else 0#u64) := by
  cases d <;> rfl

/-- `CoreStep.allocated`: the provider answers an application request with a
fresh local stream, which waits for the application. -/
theorem application_opened_took (h : Rel c s a) (room : a.upper.length < UPPER.val)
    (r : fictionet_engine_http3.OpenRequest) (w : U64) :
    ∃ b s', Http3.application_opened s r w = ok (b, s') ∧
      Took c s a (.opened (request r) w.val) b s' := by
  obtain ⟨vm, hvm, hvmv⟩ := varint_le w
  obtain ⟨m4, hm4, hm4v⟩ := u64_rem4 w
  obtain ⟨db, hdb, hdbv⟩ := dispatched_spec h r
  obtain ⟨z, hz, hzv⟩ := low_bits c r.direction
  unfold Http3.application_opened
  simp only [client_spec, bind_ok, base_spec h, uni_offset_spec, absent_spec s h.distinct, hvm, hm4,
    hz, holds_request_spec, holds_some_spec]
  rcases r with ⟨ep, tk, d⟩
  cases d with
  | Bidi =>
    simp only [Http3.pending, Http3.available, bind_ok, holds_request_spec, holds_some_spec]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨⟨hpend, hep⟩, htk⟩, hav⟩, hle⟩, habs⟩, hpar⟩ := hc
      simp only [hdb, bind_ok]
      cases db with
      | false => exact ⟨false, s, rfl, took_refused⟩
      | true =>
        have h0 : Rel c { s with application_bidi := none, available_bidi := some w }
            { a with applicationBidi := none, availableBidi := some w.val } :=
          { h with applicationBidi := rfl, availableBidi := rfl }
        obtain ⟨q, hq, hr⟩ := notify_rel h0 room (.Allocated ⟨ep, tk, .Bidi⟩ w)
        refine ⟨true, { { s with application_bidi := none, available_bidi := some w } with upper := q },
          ?_, took_step (.allocated a (request ⟨ep, tk, .Bidi⟩) w.val ?_ ?_ ?_ (hdbv.mp rfl) ?_ ?_) ?_⟩
        · simp only [↓reduceIte, Http3.complete_allocation, bind_ok]
          rw [hq]; simp
        · show a.applicationBidi = _; rw [h.applicationBidi]; exact hpend
        · show ep.val = a.epoch; rw [h.epoch, hep]
        · show 3 ≤ tk.val; have := (u64_le _ _).mp htk; simpa using this
        · show a.availableBidi = none; exact slot_none _ _ h.availableBidi hav
        · refine ⟨hvmv.mp hle, ?_, ?_, ?_⟩
          · rw [h.streams]; cases hlk : lookup s.rows.rows.val w.val
            · rfl
            · rw [hlk] at habs; cases habs
          · show a.availableBidi ≠ some w.val; rw [slot_none _ _ h.availableBidi hav]; simp
          · rw [u64_eq, hm4v, hzv] at hpar; simpa [request, direction] using hpar
        · convert hr using 2
          simp [Http3Engine.abandonAllocation, Http3Engine.allocationComplete, Http3Engine.allocationFailed,
            Http3Engine.startupFailed, request, direction, failure, lower, upper, error, cause]
    · exact ⟨false, s, rfl, took_refused⟩
  | Uni =>
    simp only [Http3.pending, Http3.available, bind_ok, holds_request_spec, holds_some_spec]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨⟨hpend, hep⟩, htk⟩, hav⟩, hle⟩, habs⟩, hpar⟩ := hc
      simp only [hdb, bind_ok]
      cases db with
      | false => exact ⟨false, s, rfl, took_refused⟩
      | true =>
        have h0 : Rel c { s with application_uni := none, available_uni := some w }
            { a with applicationUni := none, availableUni := some w.val } :=
          { h with applicationUni := rfl, availableUni := rfl }
        obtain ⟨q, hq, hr⟩ := notify_rel h0 room (.Allocated ⟨ep, tk, .Uni⟩ w)
        refine ⟨true, { { s with application_uni := none, available_uni := some w } with upper := q },
          ?_, took_step (.allocated a (request ⟨ep, tk, .Uni⟩) w.val ?_ ?_ ?_ (hdbv.mp rfl) ?_ ?_) ?_⟩
        · simp only [↓reduceIte, Http3.complete_allocation, bind_ok]
          rw [hq]; simp
        · show a.applicationUni = _; rw [h.applicationUni]; exact hpend
        · show ep.val = a.epoch; rw [h.epoch, hep]
        · show 3 ≤ tk.val; have := (u64_le _ _).mp htk; simpa using this
        · show a.availableUni = none; exact slot_none _ _ h.availableUni hav
        · refine ⟨hvmv.mp hle, ?_, ?_, ?_⟩
          · rw [h.streams]; cases hlk : lookup s.rows.rows.val w.val
            · rfl
            · rw [hlk] at habs; cases habs
          · show a.availableUni ≠ some w.val; rw [slot_none _ _ h.availableUni hav]; simp
          · rw [u64_eq, hm4v, hzv] at hpar; simpa [request, direction] using hpar
        · convert hr using 2
          simp [Http3Engine.abandonAllocation, Http3Engine.allocationComplete, Http3Engine.allocationFailed,
            Http3Engine.startupFailed, request, direction, failure, lower, upper, error, cause]
    · exact ⟨false, s, rfl, took_refused⟩

/-- `CoreStep.openFailed` (a critical stream, `startupFailed`) and
`CoreStep.allocationFailed`. -/
theorem open_failed_took (h : Rel c s a) (roomL : a.lower.length < LOWER.val)
    (roomU : a.upper.length < UPPER.val) (r : fictionet_engine_http3.OpenRequest)
    (k : fictionet_engine_http3.OpenFailure) :
    ∃ b s', Http3.open_failed s r k = ok (b, s') ∧
      Took c s a (.openFailed (request r) (failure k)) b s' := by
  obtain ⟨db, hdb, hdbv⟩ := dispatched_spec h r
  unfold Http3.open_failed
  simp only [holds_request_spec, bind_ok]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hop, hep⟩ := hc
    have pending : a.opening = some (request r) := by rw [h.opening]; exact hop
    have current : (request r).epoch = a.epoch := by
      show r.epoch.val = a.epoch; rw [h.epoch, hep]
    simp only [hdb, bind_ok]
    cases db with
    | false => exact ⟨false, s, rfl, took_refused⟩
    | true =>
      have step := Http3Engine.CoreStep.openFailed (c := c) a (request r) (failure k) pending current
        (hdbv.mp rfl)
      cases k with
      | Closed =>
        have h0 : Rel c { s with closed := true, opening := none }
            { a with opening := none, closed := true } :=
          { h with closed := rfl, opening := rfl }
        obtain ⟨q, hq, hr⟩ := notify_rel h0 roomU (.Closed .ProviderClosed)
        refine ⟨true, { { s with closed := true, opening := none } with upper := q }, ?_,
          took_step step ?_⟩
        · simp only [↓reduceIte]
          rw [hq]; simp
        · convert hr using 2
          simp [Http3Engine.abandonAllocation, Http3Engine.allocationComplete, Http3Engine.allocationFailed,
            Http3Engine.startupFailed, request, direction, failure, lower, upper, error, cause]
      | Exhausted =>
        have h0 : Rel c { s with opening := none } { a with opening := none } :=
          { h with opening := rfl }
        obtain ⟨s1, hs1, hr⟩ := connection_error_rel h0 roomL roomU .NoError
        refine ⟨true, s1, ?_, took_step step hr⟩
        simp only [↓reduceIte]
        rw [hs1]; simp
  · simp only [Http3.pending]
    rcases r with ⟨ep, tk, d⟩
    cases d with
    | Bidi =>
      simp only [holds_request_spec, bind_ok]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨hpend, hep⟩, htk⟩ := hc
        simp only [hdb, bind_ok]
        cases db with
        | false => exact ⟨false, s, rfl, took_refused⟩
        | true =>
          have h0 : Rel c { s with application_bidi := none } { a with applicationBidi := none } :=
            { h with applicationBidi := rfl }
          obtain ⟨q, hq, hr⟩ := notify_rel h0 roomU (.AllocationFailed ⟨ep, tk, .Bidi⟩ k)
          refine ⟨true, { { s with application_bidi := none } with upper := q }, ?_,
            took_step (.allocationFailed a (request ⟨ep, tk, .Bidi⟩) (failure k) ?_ ?_ ?_ (hdbv.mp rfl)) ?_⟩
          · simp only [↓reduceIte, Http3.clear_pending, bind_ok]
            rw [hq]; simp
          · show a.applicationBidi = _; rw [h.applicationBidi]; exact hpend
          · show ep.val = a.epoch; rw [h.epoch, hep]
          · show 3 ≤ tk.val; have := (u64_le _ _).mp htk; simpa using this
          · convert hr using 2
            simp [Http3Engine.abandonAllocation, Http3Engine.allocationComplete, Http3Engine.allocationFailed,
              Http3Engine.startupFailed, request, direction, failure, lower, upper, error, cause]
      · exact ⟨false, s, rfl, took_refused⟩
    | Uni =>
      simp only [holds_request_spec, bind_ok]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨hpend, hep⟩, htk⟩ := hc
        simp only [hdb, bind_ok]
        cases db with
        | false => exact ⟨false, s, rfl, took_refused⟩
        | true =>
          have h0 : Rel c { s with application_uni := none } { a with applicationUni := none } :=
            { h with applicationUni := rfl }
          obtain ⟨q, hq, hr⟩ := notify_rel h0 roomU (.AllocationFailed ⟨ep, tk, .Uni⟩ k)
          refine ⟨true, { { s with application_uni := none } with upper := q }, ?_,
            took_step (.allocationFailed a (request ⟨ep, tk, .Uni⟩) (failure k) ?_ ?_ ?_ (hdbv.mp rfl)) ?_⟩
          · simp only [↓reduceIte, Http3.clear_pending, bind_ok]
            rw [hq]; simp
          · show a.applicationUni = _; rw [h.applicationUni]; exact hpend
          · show ep.val = a.epoch; rw [h.epoch, hep]
          · show 3 ≤ tk.val; have := (u64_le _ _).mp htk; simpa using this
          · convert hr using 2
            simp [Http3Engine.abandonAllocation, Http3Engine.allocationComplete, Http3Engine.allocationFailed,
              Http3Engine.startupFailed, request, direction, failure, lower, upper, error, cause]
      · exact ⟨false, s, rfl, took_refused⟩

end Http3EngineRefines
