import Http3EngineRefines.Alloc

/-! # A stream the provider could not open

Both sides of `prepare_live` for `openFailed`: a critical stream
(`startupFailed`, RFC 9114 sections 5.3, 5.4 and 6.2.1) or an application
allocation (`allocationFailed`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

theorem dispatched_spec (h : Core c s a) (r : fictionet_engine_http3.OpenRequest) :
    ∃ b, Http3.dispatched s r = ok b ∧ (b = true ↔ Http3Engine.Lower.requestOpen (request r) ∉ a.lower) := by
  obtain ⟨xs, hxs, hxa⟩ := h.lowerHeld
  refine ⟨_, unqueued_spec c s.lower xs hxs _, ?_⟩
  rw [request_not_queued c xs r, hxa]

theorem epoch_iff (h : Core c s a) (r : fictionet_engine_http3.OpenRequest) :
    (r.epoch = s.epoch) ↔ (request r).epoch = a.epoch := by
  rw [h.epoch, u64_eq]; rfl

theorem pending_spec (s : Engine ROWS LOWER UPPER) (d : fictionet_engine_http3.Direction) :
    Http3.pending s d = ok (match d with | .Bidi => s.application_bidi | .Uni => s.application_uni) := by
  cases d <;> rfl

theorem pending_rel (h : Core c s a) (d : fictionet_engine_http3.Direction) :
    Http3Engine.applicationPending a (direction d) =
      (match d with | .Bidi => s.application_bidi | .Uni => s.application_uni).map request := by
  cases d <;> simp [Http3Engine.applicationPending, direction, h.applicationBidi, h.applicationUni]

theorem request_dir (r : fictionet_engine_http3.OpenRequest) : (request r).direction = direction r.direction := rfl

theorem live_open_failed (h : Rel c s a) (closed : a.closed = false) (r : fictionet_engine_http3.OpenRequest)
    (k : fictionet_engine_http3.OpenFailure)
    (ready : Http3Engine.InputReady c a (.openFailed (request r) (failure k))) :
    ∃ o, Http3.prepare_live s (.OpenFailed r k) = ok o ∧
      Prepared c s a (.openFailed (request r) (failure k)) o := by
  simp only [Http3.prepare_live, Http3.prepare_open_failed, holds_request_spec, bind_ok]
  obtain ⟨b, hb, hbi⟩ := dispatched_spec h.toCore r
  by_cases ho : s.opening.map request = some (request r) ∧ r.epoch = s.epoch
  · have hop : a.opening = some (request r) := by rw [h.opening]; exact ho.1
    have hep : (request r).epoch = a.epoch := (epoch_iff h.toCore r).mp ho.2
    have hcond : (decide (s.opening.map request = some (request r)) && decide (r.epoch = s.epoch)) = true := by
      simp [ho.1, ho.2]
    rw [hcond]
    simp only [↓reduceIte, hb, bind_ok]
    have small : (request r).ticket < 3 := (h.openingTicket _ hop).1
    cases hbv : b
    · -- Still queued: neither failure has a step.
      have hq : Http3Engine.Lower.requestOpen (request r) ∈ a.lower := by
        by_contra hn; rw [← hbi] at hn; rw [hbv] at hn; cases hn
      refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp)⟩
      cases hc with
      | allocationFailed _ _ _ _ app _ => omega
      | openFailed _ _ _ _ disp => exact disp hq
    · have disp := hbi.mp hbv
      have h1 : Core c { s with opening := none } { a with opening := none } :=
        { h.toCore with
          opening := rfl
          unfilled := by unfilled_of h.unfilled
          openingTicket := by intro _ hr; cases hr }
      cases k with
      | Exhausted =>
        obtain ⟨ch, hch, hA, hM, hU⟩ := plus_error_spec h
        have core := Http3Engine.CoreStep.openFailed (c := c) a (request r) .exhausted hop hep disp
        simp only [Http3Engine.startupFailed] at core
        refine ⟨some (.StartupFailed .Exhausted, ch), by simp [hch], some_of h closed ready core (Or.inr rfl)
          (error_charge h1 .NoError ch hA hM hU) fun bnd => ?_⟩
        obtain ⟨s', hs', hc, hr⟩ := connection_error_core h1 .NoError bnd
        exact ⟨s', by simp only [Http3.commit, Http3.startup_failed]; exact hs', hc, hr⟩
      | Closed =>
        obtain ⟨ch, hch, hA, hM, hU⟩ := plus_upper_spec h 1#u64 (by simp)
        have core := Http3Engine.CoreStep.openFailed (c := c) a (request r) .closed hop hep disp
        simp only [Http3Engine.startupFailed] at core
        have h2 : Core c { s with closed := true, opening := none } { a with opening := none, closed := true } :=
          { h1 with closed := rfl, unfilled := by unfilled_of h.unfilled }
        refine ⟨some (.StartupFailed .Closed, ch), by simp [hch], some_of h closed ready core (Or.inr rfl)
          ⟨?_, ?_, ?_, quiet_of h.toCore rfl rfl, ?_, ?_⟩ fun bnd => ?_⟩
        · simp only [Http3Engine.emit, List.append_nil, hA]; exact h.application
        · simp only [Http3Engine.emit, List.append_nil, hM]; exact h.mandatory
        · simp only [Http3Engine.emit, hU, h.upperCharge, List.map_append, List.sum_append]; simp
        · simp only [Http3Engine.emit, List.append_nil, hA]; exact h.applicationItems
        · simp only [Http3Engine.emit, hU, List.length_append]; simp [h.upperItems]
        · obtain ⟨s', hs', hc, hr⟩ := notify_core h2 (.Closed .ProviderClosed)
            ⟨by simpa [Http3Engine.emit, upper, cause] using bnd.2.2.1, by simpa [Http3Engine.emit] using bnd.2.2.2.2.2⟩
          exact ⟨s', by simp only [Http3.commit, Http3.startup_failed]; exact hs', hc,
            by simpa [upper, cause] using hr⟩
  · have hcond : (decide (s.opening.map request = some (request r)) && decide (r.epoch = s.epoch)) = false := by
      rw [Bool.eq_false_iff]; intro hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ho hc
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte, pending_spec, holds_request_spec, bind_ok]
    have hpend := pending_rel h.toCore r.direction
    by_cases hp : (match r.direction with | .Bidi => s.application_bidi | .Uni => s.application_uni).map request =
        some (request r) ∧ r.epoch = s.epoch ∧ r.ticket ≥ 3#u64
    · have hcond2 : (decide ((match r.direction with | .Bidi => s.application_bidi | .Uni => s.application_uni).map
          request = some (request r)) && decide (r.epoch = s.epoch) && decide (r.ticket ≥ 3#u64)) = true := by
        simp [hp.1, hp.2.1, hp.2.2]
      rw [hcond2]
      simp only [↓reduceIte, hb, bind_ok]
      have hpa : Http3Engine.applicationPending a (request r).direction = some (request r) := by
        rw [request_dir, hpend]; exact hp.1
      have hep : (request r).epoch = a.epoch := (epoch_iff h.toCore r).mp hp.2.1
      have hti : 3 ≤ (request r).ticket := by have := (u64_le _ _).mp hp.2.2; simpa [request] using this
      cases hbv : b
      · have hq : Http3Engine.Lower.requestOpen (request r) ∈ a.lower := by
          by_contra hn; rw [← hbi] at hn; rw [hbv] at hn; cases hn
        refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp)⟩
        cases hc with
        | allocationFailed _ _ _ _ _ disp => exact disp hq
        | openFailed _ _ _ _ disp => exact disp hq
      · have disp := hbi.mp hbv
        obtain ⟨ch, hch, hA, hM, hU⟩ := plus_upper_spec h 1#u64 (by simp)
        have core := Http3Engine.CoreStep.allocationFailed (c := c) a (request r) (failure k) hpa hep hti disp
        refine ⟨some (.AllocationFailed r k, ch), by simp [hch], ?_⟩
        cases hd : r.direction with
        | Bidi =>
          have e : Http3Engine.allocationFailed a (request r) (failure k) =
              Http3Engine.emit { a with applicationBidi := none } [] [upper (.AllocationFailed r k)] := by
            simp [Http3Engine.allocationFailed, request_dir, hd, direction, upper]
          rw [e] at core
          refine some_of h closed ready core (Or.inl closed) ⟨?_, ?_, ?_, quiet_of h.toCore rfl rfl, ?_, ?_⟩ fun bnd => ?_
          · simp only [Http3Engine.emit, List.append_nil, hA]; exact h.application
          · simp only [Http3Engine.emit, List.append_nil, hM]; exact h.mandatory
          · simp only [Http3Engine.emit, hU, h.upperCharge, List.map_append, List.sum_append]; simp
          · simp only [Http3Engine.emit, List.append_nil, hA]; exact h.applicationItems
          · simp only [Http3Engine.emit, hU, List.length_append]; simp [h.upperItems]
          · have h1 : Core c { s with application_bidi := none } { a with applicationBidi := none } :=
              { h.toCore with
                applicationBidi := rfl
                unfilled := by unfilled_of h.unfilled
                pendingTicket := fun r' hr' => h.pendingTicket r' (by
                  rcases hr' with hr' | hr'
                  · cases hr'
                  · exact Or.inr hr') }
            obtain ⟨s', hs', hc, hr⟩ := notify_core h1 (.AllocationFailed r k)
              ⟨by simpa [Http3Engine.emit] using bnd.2.2.1, by simpa [Http3Engine.emit] using bnd.2.2.2.2.2⟩
            exact ⟨s', by simp only [Http3.commit, Http3.clear_pending, hd, bind_ok]; exact hs', hc, hr⟩
        | Uni =>
          have e : Http3Engine.allocationFailed a (request r) (failure k) =
              Http3Engine.emit { a with applicationUni := none } [] [upper (.AllocationFailed r k)] := by
            simp [Http3Engine.allocationFailed, request_dir, hd, direction, upper]
          rw [e] at core
          refine some_of h closed ready core (Or.inl closed) ⟨?_, ?_, ?_, quiet_of h.toCore rfl rfl, ?_, ?_⟩ fun bnd => ?_
          · simp only [Http3Engine.emit, List.append_nil, hA]; exact h.application
          · simp only [Http3Engine.emit, List.append_nil, hM]; exact h.mandatory
          · simp only [Http3Engine.emit, hU, h.upperCharge, List.map_append, List.sum_append]; simp
          · simp only [Http3Engine.emit, List.append_nil, hA]; exact h.applicationItems
          · simp only [Http3Engine.emit, hU, List.length_append]; simp [h.upperItems]
          · have h1 : Core c { s with application_uni := none } { a with applicationUni := none } :=
              { h.toCore with
                applicationUni := rfl
                unfilled := by unfilled_of h.unfilled
                pendingTicket := fun r' hr' => h.pendingTicket r' (by
                  rcases hr' with hr' | hr'
                  · exact Or.inl hr'
                  · cases hr') }
            obtain ⟨s', hs', hc, hr⟩ := notify_core h1 (.AllocationFailed r k)
              ⟨by simpa [Http3Engine.emit] using bnd.2.2.1, by simpa [Http3Engine.emit] using bnd.2.2.2.2.2⟩
            exact ⟨s', by simp only [Http3.commit, Http3.clear_pending, hd, bind_ok]; exact hs', hc, hr⟩
    · have hcond2 : (decide ((match r.direction with | .Bidi => s.application_bidi | .Uni => s.application_uni).map
          request = some (request r)) && decide (r.epoch = s.epoch) && decide (r.ticket ≥ 3#u64)) = false := by
        rw [Bool.eq_false_iff]; intro hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hp ⟨hc.1.1, hc.1.2, hc.2⟩
      rw [hcond2]
      refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp)⟩
      cases hc with
      | allocationFailed _ _ pend cur app _ =>
        apply hp
        refine ⟨by rw [← hpend, ← request_dir]; exact pend, (epoch_iff h.toCore r).mpr cur, ?_⟩
        show 3#u64 ≤ r.ticket; rw [u64_le]; simpa [request] using app
      | openFailed _ _ pend cur _ =>
        exact ho ⟨by rw [← h.opening]; exact pend, (epoch_iff h.toCore r).mpr cur⟩

end Http3EngineRefines
