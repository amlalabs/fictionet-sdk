import Http3EngineRefines.Prefix

/-! # A stream the provider opened

Both sides of `prepare_live` for `opened`: a critical stream (`startup`,
RFC 9114 sections 6.2.1 and 7.2.4.2, RFC 9204 section 4.2), or an
application allocation (`allocationComplete`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

theorem available_spec (s : Engine ROWS LOWER UPPER) (d : fictionet_engine_http3.Direction) :
    Http3.available s d = ok (match d with | .Bidi => s.available_bidi | .Uni => s.available_uni) := by
  cases d <;> rfl

theorem available_rel (h : Core c s a) (d : fictionet_engine_http3.Direction) :
    Http3Engine.availableStream a (direction d) =
      (match d with | .Bidi => s.available_bidi | .Uni => s.available_uni).map (fun x : U64 => x.val) := by
  cases d <;> simp [Http3Engine.availableStream, direction, h.availableBidi, h.availableUni]

/-- The commit of an allocation: the result waits in its slot, and the
application is told. -/
theorem allocated_commit (h : Core c s a) (r : fictionet_engine_http3.OpenRequest) (w : U64)
    (fit : ((a.upper ++ [upper (.Allocated r w)]).map Output.upper).sum ≤ (capacity s.config).upper ∧
      (a.upper ++ [upper (.Allocated r w)]).length ≤ (capacity s.config).upperItems) :
    ∃ s', Http3.commit s (.Allocated r w) = ok s' ∧ s'.config = s.config ∧
      Core c s' (Http3Engine.allocationComplete a (request r) w.val) := by
  cases hd : r.direction with
  | Bidi =>
    have h1 : Core c { s with application_bidi := none, available_bidi := some w }
        { a with applicationBidi := none, availableBidi := some w.val } :=
      { h with
        applicationBidi := rfl
        availableBidi := rfl
        unfilled := by unfilled_of h.unfilled
        pendingTicket := fun r' hr' => h.pendingTicket r' (by
          rcases hr' with hr' | hr'
          · cases hr'
          · exact Or.inr hr') }
    obtain ⟨s', hs', hc, hr⟩ := notify_core h1 (.Allocated r w) fit
    refine ⟨s', by simp only [Http3.commit, Http3.complete_allocation, hd, bind_ok]; exact hs', hc, ?_⟩
    have e : Http3Engine.allocationComplete a (request r) w.val =
        Http3Engine.emit { a with applicationBidi := none, availableBidi := some w.val } [] [upper (.Allocated r w)] := by
      simp [Http3Engine.allocationComplete, request_dir, hd, direction, upper]
    rw [e]; exact hr
  | Uni =>
    have h1 : Core c { s with application_uni := none, available_uni := some w }
        { a with applicationUni := none, availableUni := some w.val } :=
      { h with
        applicationUni := rfl
        availableUni := rfl
        unfilled := by unfilled_of h.unfilled
        pendingTicket := fun r' hr' => h.pendingTicket r' (by
          rcases hr' with hr' | hr'
          · exact Or.inl hr'
          · cases hr') }
    obtain ⟨s', hs', hc, hr⟩ := notify_core h1 (.Allocated r w) fit
    refine ⟨s', by simp only [Http3.commit, Http3.complete_allocation, hd, bind_ok]; exact hs', hc, ?_⟩
    have e : Http3Engine.allocationComplete a (request r) w.val =
        Http3Engine.emit { a with applicationUni := none, availableUni := some w.val } [] [upper (.Allocated r w)] := by
      simp [Http3Engine.allocationComplete, request_dir, hd, direction, upper]
    rw [e]; exact hr

/-- `CoreStep.allocated`, once the stream identity's residue is computed. -/
theorem app_opened_rest (h : Rel c s a) (closed : a.closed = false) (r : fictionet_engine_http3.OpenRequest)
    (w : U64) (ready : Http3Engine.InputReady c a (.opened (request r) w.val))
    (hti : 3 ≤ r.ticket.val) (m4 : U64) (hm4v : m4.val = w.val % 4) (i1 : U64)
    (hi1 : i1.val = (if c.role = .client then 0 else 1) + (if direction r.direction = .uni then 2 else 0)) :
    ∃ o, (if (decide (Option.map request (match r.direction with
              | fictionet_engine_http3.Direction.Bidi => s.application_bidi
              | fictionet_engine_http3.Direction.Uni => s.application_uni) = some (request r)) &&
            decide (r.epoch = s.epoch) && decide (r.ticket ≥ 3#u64) &&
            decide ¬(match r.direction with
              | fictionet_engine_http3.Direction.Bidi => s.available_bidi
              | fictionet_engine_http3.Direction.Uni => s.available_uni).isSome = true &&
            decide (w ≤ fictionet_engine_http3.VARINT_MAX) && decide (a.streams w.val = none) &&
            decide (m4 = i1)) = true then
          (do
            let b3 ← Http3.dispatched s r
            if b3 = true then do
                let c ← Http3.plus_upper s 1#u64
                ok (some (fictionet_engine_http3.Transition.Allocated r w, c))
              else ok none)
        else ok none) = ok o ∧ Prepared c s a (.opened (request r) w.val) o := by
  have hpend := pending_rel h.toCore r.direction
  have havail := available_rel h.toCore r.direction
  have hmod : (m4 = i1) ↔ w.val % 4 = (if c.role = .client then 0 else 1) +
      (if direction r.direction = .uni then 2 else 0) := by rw [u64_eq, hm4v, hi1]
  have hti' : r.ticket ≥ 3#u64 := by rw [ge_iff_le, u64_le]; simpa using hti
  have no_open : ¬ a.opening = some (request r) := by
    intro ho
    have := (h.openingTicket _ ho).1
    simp [request] at this; omega
  by_cases hgo : Http3Engine.applicationPending a (request r).direction = some (request r) ∧
      (request r).epoch = a.epoch ∧ Http3Engine.availableStream a (request r).direction = none ∧
      Http3Engine.VarInt w.val ∧ a.streams w.val = none ∧
      w.val % 4 = (if c.role = .client then 0 else 1) + (if direction r.direction = .uni then 2 else 0)
  · obtain ⟨hpa, hep, hav, hvar, habs, hm⟩ := hgo
    have hcond : (decide (Option.map request (match r.direction with
              | fictionet_engine_http3.Direction.Bidi => s.application_bidi
              | fictionet_engine_http3.Direction.Uni => s.application_uni) = some (request r)) &&
            decide (r.epoch = s.epoch) && decide (r.ticket ≥ 3#u64) &&
            decide ¬(match r.direction with
              | fictionet_engine_http3.Direction.Bidi => s.available_bidi
              | fictionet_engine_http3.Direction.Uni => s.available_uni).isSome = true &&
            decide (w ≤ fictionet_engine_http3.VARINT_MAX) && decide (a.streams w.val = none) &&
            decide (m4 = i1)) = true := by
      have e1 : Option.map request (match r.direction with
          | fictionet_engine_http3.Direction.Bidi => s.application_bidi
          | fictionet_engine_http3.Direction.Uni => s.application_uni) = some (request r) := by
        have := hpa; rw [request_dir, hpend] at this; exact this
      have e2 : r.epoch = s.epoch := (epoch_iff h.toCore r).mpr hep
      have e3 : (match r.direction with
          | fictionet_engine_http3.Direction.Bidi => s.available_bidi
          | fictionet_engine_http3.Direction.Uni => s.available_uni).isSome = false := by
        rw [request_dir, havail] at hav
        cases hx : (match r.direction with
          | fictionet_engine_http3.Direction.Bidi => s.available_bidi
          | fictionet_engine_http3.Direction.Uni => s.available_uni) <;> simp_all
      simp [e1, e2, hti', e3, (varint_le w).mpr hvar, habs, hmod.mpr (by rw [← request_dir]; exact hm)]
    rw [hcond]
    simp only [↓reduceIte]
    obtain ⟨b, hb, hbi⟩ := dispatched_spec h.toCore r
    rw [hb, bind_ok]
    cases hbv : b
    · have hq : Http3Engine.Lower.requestOpen (request r) ∈ a.lower := by
        by_contra hn; rw [← hbi] at hn; rw [hbv] at hn; cases hn
      refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp)⟩
      cases hc with
      | allocated _ _ _ _ _ disp _ _ => exact disp hq
      | opened _ _ _ pend _ _ _ _ => exact no_open pend
    · have disp := hbi.mp hbv
      obtain ⟨ch, hch, hA, hM, hU⟩ := plus_upper_spec h 1#u64 (by simp)
      have fresh : Http3Engine.FreshLocal c a (request r).direction w.val :=
        ⟨hvar, habs, by rw [hav]; simp, by rw [request_dir]; exact hm⟩
      have cstep := Http3Engine.CoreStep.allocated (c := c) a (request r) w.val hpa hep
        (by simpa [request] using hti) disp hav fresh
      refine ⟨some (.Allocated r w, ch), by simp [hch], some_of h closed ready cstep (Or.inl ?_)
        ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ fun b => ?_⟩
      · cases hd : r.direction <;> simp [Http3Engine.allocationComplete, request_dir, hd, direction,
          Http3Engine.emit, closed]
      · have : (Http3Engine.allocationComplete a (request r) w.val).lower = a.lower := by
          cases hd : r.direction <;> simp [Http3Engine.allocationComplete, request_dir, hd, direction, Http3Engine.emit]
        rw [this, hA.1]; exact h.application
      · have : (Http3Engine.allocationComplete a (request r) w.val).lower = a.lower := by
          cases hd : r.direction <;> simp [Http3Engine.allocationComplete, request_dir, hd, direction, Http3Engine.emit]
        have hdf : Output.deferred (Http3Engine.allocationComplete a (request r) w.val) = Output.deferred a := by
          cases hd : r.direction <;> simp [Http3Engine.allocationComplete, request_dir, hd, direction,
            Http3Engine.emit, Output.deferred]
        rw [this, hdf, hM]; exact h.mandatory
      · have : (Http3Engine.allocationComplete a (request r) w.val).upper = a.upper ++ [upper (.Allocated r w)] := by
          cases hd : r.direction <;> simp [Http3Engine.allocationComplete, request_dir, hd, direction,
            Http3Engine.emit, upper]
        rw [this, hU.1, h.upperCharge, List.map_append, List.sum_append]; simp
      · have hd : (Http3Engine.allocationComplete a (request r) w.val).deferredControl = a.deferredControl ∧
            (Http3Engine.allocationComplete a (request r) w.val).qpack = a.qpack := by
          cases hd : r.direction <;> simp [Http3Engine.allocationComplete, request_dir, hd, direction, Http3Engine.emit]
        exact quiet_of h.toCore hd.1 hd.2
      · have : (Http3Engine.allocationComplete a (request r) w.val).lower = a.lower := by
          cases hd : r.direction <;> simp [Http3Engine.allocationComplete, request_dir, hd, direction, Http3Engine.emit]
        rw [this, hA.2]; exact h.applicationItems
      · have : (Http3Engine.allocationComplete a (request r) w.val).upper = a.upper ++ [upper (.Allocated r w)] := by
          cases hd : r.direction <;> simp [Http3Engine.allocationComplete, request_dir, hd, direction,
            Http3Engine.emit, upper]
        rw [this, hU.2, h.upperItems, List.length_append]; simp
      · have : (Http3Engine.allocationComplete a (request r) w.val).upper = a.upper ++ [upper (.Allocated r w)] := by
          cases hd : r.direction <;> simp [Http3Engine.allocationComplete, request_dir, hd, direction,
            Http3Engine.emit, upper]
        have fit := b.2.2.1
        have fitI := b.2.2.2.2.2
        rw [this] at fit fitI
        exact allocated_commit h.toCore r w ⟨fit, fitI⟩
  · have hcond : (decide (Option.map request (match r.direction with
              | fictionet_engine_http3.Direction.Bidi => s.application_bidi
              | fictionet_engine_http3.Direction.Uni => s.application_uni) = some (request r)) &&
            decide (r.epoch = s.epoch) && decide (r.ticket ≥ 3#u64) &&
            decide ¬(match r.direction with
              | fictionet_engine_http3.Direction.Bidi => s.available_bidi
              | fictionet_engine_http3.Direction.Uni => s.available_uni).isSome = true &&
            decide (w ≤ fictionet_engine_http3.VARINT_MAX) && decide (a.streams w.val = none) &&
            decide (m4 = i1)) = false := by
      rw [Bool.eq_false_iff]; intro hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨e1, e2⟩, _⟩, e3⟩, e4⟩, e5⟩, e6⟩ := hc
      apply hgo
      refine ⟨by rw [request_dir, hpend]; exact e1, (epoch_iff h.toCore r).mp e2, ?_, (varint_le w).mp e4, e5,
        by rw [← request_dir]; exact hmod.mp e6⟩
      rw [request_dir, havail]
      cases hx : (match r.direction with
        | fictionet_engine_http3.Direction.Bidi => s.available_bidi
        | fictionet_engine_http3.Direction.Uni => s.available_uni) <;> simp_all
    rw [hcond]
    refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp)⟩
    cases hc with
    | allocated _ _ pend cur _ _ empty fresh =>
      exact hgo ⟨pend, cur, empty, fresh.1, fresh.2.1, by rw [← request_dir]; exact fresh.2.2.2⟩
    | opened _ _ _ pend _ _ _ _ => exact no_open pend

end Http3EngineRefines
