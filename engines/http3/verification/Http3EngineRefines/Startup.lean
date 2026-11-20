import Http3EngineRefines.Reads

/-! # Startup requests and local allocation

Both sides of `prepare_live` for `sendOpportunity`, `openQpack`, `allocate`
and `abandonAllocation` (RFC 9114 sections 6.2.1 and 7.2.4.2, RFC 9204
section 4.2, RFC 9000 sections 2.1 and 4.6). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

theorem slot_none (o : Option U64) (x : Option Nat) (h : x = o.map (·.val)) (hn : o.isSome = false) :
    x = none := by
  subst h; cases o <;> simp_all

theorem slot_some (o : Option U64) (x : Option Nat) (h : x = o.map (·.val)) (hs : o.isSome = true) :
    x ≠ none := by
  subst h; cases o <;> simp_all

theorem slot_iff (o : Option U64) (x : Option Nat) (h : x = o.map (·.val)) :
    o.isSome = true ↔ x ≠ none := by
  subst h; cases o <;> simp_all

theorem req_iff (o : Option fictionet_engine_http3.OpenRequest) (x : Option Http3Stream.OpenRequest)
    (h : x = o.map request) : o.isSome = true ↔ x ≠ none := by
  subst h; cases o <;> simp_all

theorem slot_eq_iff (o : Option U64) (x : Option Nat) (h : x = o.map (·.val)) (w : U64) :
    (match o with | some v => decide (v = w) | none => false) = true ↔ x = some w.val := by
  subst h; cases o <;> simp [u64_eq]

/-- `Deque::is_empty` is the negation of `len() > 0`. -/
theorem deque_is_empty_of_len {T : Type} {N : Usize} (d : fictionet_core.deque.Deque T N) (n : Usize)
    (hn : fictionet_core.deque.Deque.impl.len d = ok n) :
    fictionet_core.deque.Deque.is_empty d = ok (!decide (n > 0#usize)) := by
  have hlen : d.len = n := by simpa [fictionet_core.deque.Deque.impl.len] using hn
  have hz : n = 0#usize ↔ ¬ n > 0#usize := by
    constructor
    · rintro rfl e; have := (UScalar.lt_equiv _ _).mp e; simp at this
    · intro e; apply UScalar.eq_of_val_eq; by_contra hne
      exact e ((UScalar.lt_equiv _ _).mpr (by simp at hne ⊢; omega))
  unfold fictionet_core.deque.Deque.is_empty
  rw [hlen]; simp [hz]

/-- No queued barrier outside a restart. -/
theorem no_barriers (h : Core c s a) (hn : a.restartPending = none) :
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

theorem flush_of (b : Http3Engine.Connection) (hq : b.qpack = {}) : Http3Engine.flushFeedback b = b := by
  unfold Http3Engine.flushFeedback
  split
  · rfl
  · simp [hq]

/-- `nextCritical`: the control stream first, then the decoder stream when
feedback is owed (no insert is received unreported in this engine). -/
theorem next_critical_spec (h : Core c s a) :
    ∃ o, Http3.next_critical s = ok o ∧ o.map critical = Http3Engine.nextCritical a := by
  obtain ⟨ids, hids, hfa⟩ := h.feedbackHeld
  obtain ⟨n, hn, hnv⟩ := DequeProofs.len_spec s.feedback ids hids
  have hq := h.unfilled.qpack
  unfold Http3.next_critical Http3Engine.nextCritical
  simp only [holds_some_spec, bind_ok, deque_is_empty_of_len s.feedback n hn]
  have hlc := slot_iff _ _ h.localControl
  have hld := slot_iff _ _ h.localDecoder
  have hins : ¬ a.qpack.reportedReceived < a.qpack.decoding.insertCount := by rw [hq]; simp
  have hemp : (a.qpack.feedback.isEmpty = false) ↔ 0 < n.val := by
    rw [hfa, hnv]; cases ids <;> simp
  by_cases c1 : s.local_control.isSome = true
  · have ac : a.localControl ≠ none := hlc.mp c1
    simp only [c1, ↓reduceIte, ac]
    by_cases c2 : s.local_decoder.isSome = true
    · have ad : a.localDecoder ≠ none := hld.mp c2
      refine ⟨none, by simp [c2], ?_⟩
      simp [ad]
    · have ad : a.localDecoder = none := by
        by_contra hx; exact c2 (hld.mpr hx)
      by_cases c3 : 0 < n.val
      · have hgt : n > 0#usize := (UScalar.lt_equiv _ _).mpr (by simpa using c3)
        refine ⟨some .Decoder, by simp [c2, hgt], ?_⟩
        have : a.qpack.feedback.isEmpty = false := hemp.mpr c3
        simp [ad, this, critical]
      · have hgt : ¬ n > 0#usize := fun e => c3 (by have := (UScalar.lt_equiv _ _).mp e; simpa using this)
        refine ⟨none, by simp [c2, hgt], ?_⟩
        have : a.qpack.feedback.isEmpty = true := by
          cases he : a.qpack.feedback.isEmpty
          · exact absurd (hemp.mp he) c3
          · rfl
        simp [ad, this, hins]
  · have ac : a.localControl = none := by by_contra hx; exact c1 (hlc.mpr hx)
    refine ⟨some .Control, by simp [c1], ?_⟩
    simp [ac, critical]

theorem ticket_spec (k : fictionet_engine_http3.Critical) :
    ∃ t : U64, fictionet_engine_http3.Critical.ticket k = ok t ∧ t.val = (critical k).ticket := by
  cases k
  · exact ⟨0#u64, rfl, rfl⟩
  · exact ⟨1#u64, rfl, rfl⟩
  · exact ⟨2#u64, rfl, rfl⟩

/-- The charge after one more mandatory command of charge one. -/
theorem charge_first_mandatory (h : Core c s a) (x : Http3Engine.Lower) (ch : fictionet_engine_http3.Charge)
    (hx : Output.Mandatory x = true) (hl : Output.lower x = 1)
    (hA : ch.application = s.charge.application ∧ ch.application_items = s.charge.application_items)
    (hM : ch.mandatory.val = s.charge.mandatory.val + 1)
    (hU : ch.upper = s.charge.upper ∧ ch.upper_items = s.charge.upper_items)
    (a' : Http3Engine.Connection) (hlo : a'.lower = x :: a.lower)
    (hup : a'.upper = a.upper) (hd : a'.deferredControl = a.deferredControl)
    (hq : a'.qpack = a.qpack) : ChargeOf ch a' := by
  refine ⟨?_, ?_, ?_, quiet_of h hd hq, ?_, ?_⟩
  · rw [hlo, app_cons, hA.1, h.application]; simp [hx]
  · rw [hlo, man_cons, hM, h.mandatory, deferred_eq hd hq]; simp [hx, hl]; omega
  · rw [hup, hU.1]; exact h.upperCharge
  · rw [hlo, items_cons, hA.2, h.applicationItems]; simp [hx]
  · rw [hup, hU.2]; exact h.upperItems

/-- `requestCritical`: ask for a critical stream ahead of queued output. -/
theorem request_critical_core (h : Core c s a) (hn : a.restartPending = none)
    (k : fictionet_engine_http3.Critical)
    (fit : Output.Bounded (capacity s.config) (Http3Engine.requestCritical a (critical k))) :
    ∃ s', Http3.request_critical s k = ok s' ∧ s'.config = s.config ∧
      Core c s' (Http3Engine.requestCritical a (critical k)) := by
  obtain ⟨t, ht, htv⟩ := ticket_spec k
  let r : fictionet_engine_http3.OpenRequest := ⟨s.epoch, t, .Uni⟩
  have h0 : Core c { s with opening := some r } { a with opening := some (request r) } :=
    { h with
      opening := rfl
      unfilled := by unfilled_of h.unfilled
      openingTicket := by
        intro r' hr'
        simp only [Option.some.injEq] at hr'
        subst hr'
        refine ⟨?_, rfl⟩
        simp only [request, r, htv]
        cases k <;> decide }
  obtain ⟨hb, hnb⟩ := no_barriers h hn
  have e : Http3Engine.requestCritical a (critical k) =
      { { a with opening := some (request r) } with lower := lower c (.RequestOpen r) :: a.lower } := by
    unfold Http3Engine.requestCritical Http3Engine.criticalRequest
    simp only [hb, hnb, List.nil_append, List.singleton_append]
    simp [r, request, lower, direction, h.epoch, htv]
  rw [e] at fit ⊢
  obtain ⟨s', hs', hc, hr⟩ := command_first_core h0 (.RequestOpen r) ⟨fit.1, fit.2.1, fit.2.2.2.2.1⟩ rfl
  exact ⟨s', by simp only [Http3.request_critical, ht, bind_ok]; exact hs', hc, hr⟩

theorem request_critical_charge (h : Rel c s a) (hn : a.restartPending = none)
    (k : fictionet_engine_http3.Critical) :
    ∃ ch, Http3.plus_mandatory s 1#u64 = ok ch ∧
      ChargeOf ch (Http3Engine.requestCritical a (critical k)) := by
  obtain ⟨ch, hch, hA, hM, hU⟩ := plus_mandatory_spec h 1#u64 (by simp)
  refine ⟨ch, hch, charge_first_mandatory h.toCore (.requestOpen (Http3Engine.criticalRequest a (critical k))) ch
    (by cases k <;> simp [Output.Mandatory, Http3Engine.criticalRequest, critical, Http3Engine.Critical.ticket]) rfl hA (by simpa using hM) hU _ ?_ rfl ?_ ?_⟩
  rotate_left
  · rfl
  · rfl
  obtain ⟨hb, hnb⟩ := no_barriers h.toCore hn
  unfold Http3Engine.requestCritical
  simp [hb, hnb]

/-- A send opportunity that asks for no critical stream: only the owed
decoder feedback goes out (`flushFeedback`). -/
theorem flush_prepared (h : Rel c s a) (closed : a.closed = false)
    (ready : Http3Engine.InputReady c a .sendOpportunity)
    (same : Http3Engine.requestStartup a = a) :
    Prepared c s a .sendOpportunity (some (.Flush, s.charge)) := by
  have core := Http3Engine.CoreStep.startup (c := c) a
  rw [same] at core
  have hq := h.unfilled.qpack
  obtain ⟨_, _, _, _, fC, fS⟩ := flush_charges a a.qpack.feedback hq
  refine some_of h closed ready core (Or.inl (by rw [fC]; exact closed))
    (chargeOf_flush (charge_same h.toCore rfl rfl rfl rfl) hq) fun _ => ?_
  have b := h.bounded
  obtain ⟨s', hs', hc, _, hr⟩ := flush_core h.toCore ⟨b.2.2.2.2.1, b.2.1⟩
  exact ⟨s', by simp only [Http3.commit]; exact hs', hc, hr⟩

theorem live_send (h : Rel c s a) (closed : a.closed = false)
    (ready : Http3Engine.InputReady c a .sendOpportunity) :
    ∃ o, Http3.prepare_live s .SendOpportunity = ok o ∧ Prepared c s a .sendOpportunity o := by
  have hn : a.restartPending = none := by
    unfold Http3Engine.InputReady at ready
    cases hr : a.restartPending with
    | none => rfl
    | some _ => rw [hr] at ready; exact absurd ready (by simp)
  simp only [Http3.prepare_live, Http3.prepare_startup, holds_any_request_spec, bind_ok]
  by_cases busy : (s.opening.isSome || s.application_uni.isSome) = true
  · have same : Http3Engine.requestStartup a = a := by
      unfold Http3Engine.requestStartup
      simp only [Bool.or_eq_true] at busy
      rcases busy with b | b
      · have := (req_iff _ _ h.opening).mp b
        simp [Option.isSome_iff_ne_none.mpr this]
      · have := (req_iff _ _ h.applicationUni).mp b
        simp [Option.isSome_iff_ne_none.mpr this]
    exact ⟨some (.Flush, s.charge), by simp [busy], flush_prepared h closed ready same⟩
  · simp only [busy, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at busy
    obtain ⟨b1, b2⟩ := busy
    have o1 : a.opening = none := by rw [h.opening]; cases hx : s.opening <;> simp_all
    have o2 : a.applicationUni = none := by rw [h.applicationUni]; cases hx : s.application_uni <;> simp_all
    obtain ⟨o, ho, hov⟩ := next_critical_spec h.toCore
    rw [ho, bind_ok]
    cases o with
    | none =>
      have same : Http3Engine.requestStartup a = a := by
        unfold Http3Engine.requestStartup
        simp [o1, o2, ← hov]
      exact ⟨some (.Flush, s.charge), by simp, flush_prepared h closed ready same⟩
    | some k =>
      have e : Http3Engine.requestStartup a = Http3Engine.requestCritical a (critical k) := by
        unfold Http3Engine.requestStartup
        simp [o1, o2, ← hov]
      have core := Http3Engine.CoreStep.startup (c := c) a
      rw [e] at core
      have hq : (Http3Engine.requestCritical a (critical k)).qpack = { feedback := a.qpack.feedback, encoding := { capacity := a.qpack.encoding.capacity }, decoding := { insertCount := a.qpack.decoding.insertCount, capacity := a.qpack.decoding.capacity }, reportedReceived := a.qpack.decoding.insertCount } := by
        simp only [Http3Engine.requestCritical]; exact h.unfilled.qpack
      obtain ⟨ch, hch, hcharge⟩ := request_critical_charge h hn k
      obtain ⟨_, _, _, _, fC, _⟩ := flush_charges _ _ hq
      refine ⟨some (.RequestStartup k, ch), by simp [hch],
        some_of h closed ready core (Or.inl (by rw [fC]; simp [Http3Engine.requestCritical, closed]))
          (chargeOf_flush hcharge hq) fun bnd => ?_⟩
      obtain ⟨s1, hs1, hc1, h1⟩ := request_critical_core h.toCore hn k (bounded_of_flush hq bnd)
      have b := bounded_of_flush hq bnd
      obtain ⟨s2, hs2, hc2, _, h2⟩ := flush_core h1 (by rw [hc1]; exact ⟨b.2.2.2.2.1, b.2.1⟩)
      refine ⟨s2, ?_, by rw [hc2, hc1], h2⟩
      simp only [Http3.commit]
      rw [hs1, bind_ok]; exact hs2

theorem is_qpack_spec (k : fictionet_engine_http3.Critical) :
    fictionet_engine_http3.is_qpack k = ok (decide (critical k ≠ .control)) := by
  cases k <;> rfl

theorem missing_spec (h : Core c s a) (k : fictionet_engine_http3.Critical) :
    Http3.missing s k = ok (Http3Engine.missingCritical a (critical k)) := by
  cases k <;> simp [Http3.missing, holds_some_spec, Http3Engine.missingCritical, critical,
    h.localControl, h.localEncoder, h.localDecoder]

theorem live_qpack (h : Rel c s a) (closed : a.closed = false) (k : fictionet_engine_http3.Critical)
    (ready : Http3Engine.InputReady c a (.openQpack (critical k))) :
    ∃ o, Http3.prepare_live s (.OpenQpack k) = ok o ∧ Prepared c s a (.openQpack (critical k)) o := by
  have hn : a.restartPending = none := by
    unfold Http3Engine.InputReady at ready
    cases hr : a.restartPending with
    | none => rfl
    | some _ => rw [hr] at ready; exact absurd ready (by simp)
  simp only [Http3.prepare_live, Http3.prepare_qpack, is_qpack_spec, holds_some_spec, missing_spec h.toCore,
    holds_any_request_spec, bind_ok]
  have iff : (decide (critical k ≠ .control) && s.local_control.isSome &&
      Http3Engine.missingCritical a (critical k) && decide ¬s.opening.isSome = true &&
      decide ¬s.application_uni.isSome = true) = true ↔
      Http3Engine.CanRequestQpack a (critical k) := by
    unfold Http3Engine.CanRequestQpack
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [slot_iff _ _ h.localControl, req_iff _ _ h.opening, req_iff _ _ h.applicationUni]
    tauto
  by_cases go : (decide (critical k ≠ .control) && s.local_control.isSome &&
      Http3Engine.missingCritical a (critical k) && decide ¬s.opening.isSome = true &&
      decide ¬s.application_uni.isSome = true) = true
  · obtain ⟨ch, hch, hcharge⟩ := request_critical_charge h hn k
    have core := Http3Engine.CoreStep.openQpack (c := c) a (critical k) (iff.mp go)
    refine ⟨some (.RequestCritical k, ch), by simp only [go, ↓reduceIte, hch, bind_ok],
      some_of h closed ready core (Or.inl (by simp [Http3Engine.requestCritical, closed])) hcharge
        fun b => ?_⟩
    obtain ⟨s', hs', hc, hr⟩ := request_critical_core h.toCore hn k b
    exact ⟨s', by simp only [Http3.commit]; exact hs', hc, hr⟩
  · refine ⟨none, by simp only [go, Bool.false_eq_true, ↓reduceIte], none_of (fun a' hc => ?_) (by simp) (by simp)⟩
    cases hc with
    | openQpack _ valid => exact go (iff.mpr valid)

end Http3EngineRefines
