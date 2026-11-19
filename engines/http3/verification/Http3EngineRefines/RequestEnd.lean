import Http3EngineRefines.RowSteps

/-! # The end of a request row's receiving half

FIN on a request row before its HEADERS cancels the request with
H3_REQUEST_INCOMPLETE (`processFinish`, `cancelStream`, RFC 9114 sections
4.1 and 4.1.1); RESET_STREAM abandons it and tells the application (RFC 9114
section 4.1.2). Both abandon the stream's field sections: the decoder owes a
Stream Cancellation when the dynamic table is in use (`abandon`, RFC 9204
section 4.4.2). Only a server has request rows in this engine, and none has
taken a HEADERS frame yet. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-- One more Stream Cancellation owed for stream `w` (`abandon`'s queue). -/
def oweFeedback (a : Http3Engine.Connection) (w : Nat) : Http3Engine.Connection :=
  { a with qpack := { a.qpack with feedback := a.qpack.feedback ++ [(.streamCancel w, 0)] } }

theorem one_if_spec (b : Bool) : fictionet_engine_http3.one_if b = ok (if b then 1#u64 else 0#u64) := by
  cases b <;> rfl

/-- A Stream Cancellation becomes owed: one more mandatory unit. -/
theorem owe_core (h : Core c s a) (w : U64)
    (fit : Output.mandatoryCharge a.lower + Output.deferred a + 1 ≤ (capacity s.config).mandatory) :
    ∃ s', Http3.owe_cancellation s w = ok s' ∧ s'.config = s.config ∧ Core c s' (oweFeedback a w.val) := by
  obtain ⟨ids, hids, hfa⟩ := h.feedbackHeld
  have hdef := deferred_feedback h
  rw [hfa, List.length_map] at hdef
  have cm := h.fits.capacityMandatory
  have hl := h.fits.lower
  simp only [capacity] at fit
  obtain ⟨m, hm, hmv⟩ := u64_add s.charge.mandatory 1#u64 (by rw [h.mandatory]; simp; omega)
  obtain ⟨r, d, hd, hdh⟩ := DequeProofs.push_back_spec s.feedback ids hids w
  rcases hdh with ⟨_, _, hd'⟩ | ⟨hfull, _, _⟩
  swap; · omega
  have hq := h.unfilled.qpack
  obtain ⟨u1, u2, _, u4⟩ := h.unfilled
  refine ⟨{ s with feedback := d, charge := { s.charge with mandatory := m } }, ?_, rfl, { h with
    mandatory := by
      rw [hmv, h.mandatory]
      simp only [oweFeedback, Output.deferred, List.length_append, List.length_singleton]
      simp only [Output.deferred] at hdef ⊢
      simp; omega
    feedbackHeld := ⟨ids ++ [w], hd', by simp [oweFeedback, hfa, owed]⟩
    unfilled := ⟨u1, u2,
      by simp only [oweFeedback]; rw [hq], u4⟩ }⟩
  unfold Http3.owe_cancellation
  rw [hm, bind_ok, hd]
  simp


/-! ## Projections -/

theorem floor_cancelled (b : Http3Engine.Connection) (w : Nat) (e : Http3Engine.Error) (r : Bool) :
    Http3Engine.acceptedFloor b [.cancelled w e r] = b.goawayFloor := rfl

theorem floor_aborted (b : Http3Engine.Connection) (w : Nat) :
    Http3Engine.acceptedFloor b [.requestAborted w] = b.goawayFloor := rfl

theorem floor_nil (b : Http3Engine.Connection) : Http3Engine.acceptedFloor b [] = b.goawayFloor := rfl

theorem deferred_owe (a : Http3Engine.Connection) (w : Nat) :
    Output.deferred (oweFeedback a w) = Output.deferred a + 1 := by
  simp [Output.deferred, oweFeedback]; omega

theorem putStream_putStream (a : Http3Engine.Connection) (w : Nat) (r r' : Http3Engine.Stream) :
    Http3Engine.putStream (Http3Engine.putStream a w r) w r' = Http3Engine.putStream a w r' := by
  unfold Http3Engine.putStream
  by_cases hw : w ∈ a.streamIds
  · simp [hw]; funext x; by_cases hx : x = w <;> simp [hx]
  · simp [hw]; funext x; by_cases hx : x = w <;> simp [hx]

/-- A request row still receiving belongs to a server and has not been
abandoned. -/
theorem request_row_facts (h : Core c s a) {w : Nat} {v : fictionet_engine_http3.Row}
    (hs : a.streams w = some (row v)) (hk : kind v.kind = .request) (ho : v.receiving_open = true) :
    c.role = .server ∧ v.receiving_abandoned = false ∧ v.sending = .Initial := by
  have hkr : (row v).kind = .request := by simpa [row] using hk
  refine ⟨h.clientRequests w _ hs hkr, ?_⟩
  obtain ⟨_, _, hrecv⟩ := h.requestsOpen w _ hs hkr
  obtain ⟨hr, hd⟩ := hrecv (by simpa [row] using ho)
  refine ⟨?_, ?_⟩
  · cases hb : v.receiving_abandoned
    · rfl
    · simp [row, hb] at hr
  · cases hb : v.sending
    · rfl
    · simp [row, hb, sendingOf] at hd

/-! ## FIN before HEADERS -/

/-- The row after FIN before HEADERS: both halves end and the application is
told; `abandon` says a Stream Cancellation becomes owed. -/
def cancelRow (v : fictionet_engine_http3.Row) (abandon : Bool) : fictionet_engine_http3.Row :=
  { v with
    receiving_open := false, sending_open := false, cancellation_notified := true,
    decoding_abandoned := v.decoding_abandoned || abandon, pending := .Empty }

/-- The spec state after FIN before HEADERS on request row `w`, before the
notice: the row, the RESET_STREAM of an open sending half, and the owed
Stream Cancellation, in the order the engine makes them. -/
def cancelledMid (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon : Bool) : Http3Engine.Connection :=
  let a1 := Http3Engine.putStream a w (row (cancelRow v abandon))
  let a2 := if v.sending_open then Http3Engine.emit a1 [.reset w .requestIncomplete] [] else a1
  if abandon then oweFeedback a2 w else a2

/-- The spec state after FIN before HEADERS: `cancelledMid`, and the notice
unless one was already given. -/
def cancelled (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon retry : Bool) : Http3Engine.Connection :=
  if v.cancellation_notified then cancelledMid a w v abandon
  else Http3Engine.emit (cancelledMid a w v abandon) [] [.cancelled w .requestIncomplete retry]

theorem cancelledMid_lower (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon : Bool) : (cancelledMid a w v abandon).lower =
      a.lower ++ (if v.sending_open then [.reset w .requestIncomplete] else []) := by
  unfold cancelledMid oweFeedback
  cases v.sending_open <;> cases abandon <;> simp [Http3Engine.emit, Http3Engine.putStream]

theorem cancelledMid_upper (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon : Bool) : (cancelledMid a w v abandon).upper = a.upper := by
  unfold cancelledMid oweFeedback
  cases v.sending_open <;> cases abandon <;> simp [Http3Engine.emit, Http3Engine.putStream]

theorem cancelledMid_deferred (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon : Bool) : Output.deferred (cancelledMid a w v abandon) =
      Output.deferred a + (if abandon then 1 else 0) := by
  unfold cancelledMid
  cases v.sending_open <;> cases abandon <;>
    simp only [Bool.false_eq_true, ↓reduceIte, deferred_emit, deferred_owe, deferred_putStream] <;> rfl

theorem cancelledMid_outstanding (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon : Bool) : (cancelledMid a w v abandon).qpack.outstanding = a.qpack.outstanding := by
  unfold cancelledMid oweFeedback
  cases v.sending_open <;> cases abandon <;> simp [Http3Engine.emit, Http3Engine.putStream]

theorem cancelled_lower (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon retry : Bool) : (cancelled a w v abandon retry).lower =
      a.lower ++ (if v.sending_open then [.reset w .requestIncomplete] else []) := by
  unfold cancelled
  cases v.cancellation_notified <;> simp [Http3Engine.emit, cancelledMid_lower]

theorem cancelled_upper (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon retry : Bool) : (cancelled a w v abandon retry).upper =
      a.upper ++ (if v.cancellation_notified then [] else [.cancelled w .requestIncomplete retry]) := by
  unfold cancelled
  cases v.cancellation_notified <;> simp [Http3Engine.emit, cancelledMid_upper]

theorem cancelled_deferred (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon retry : Bool) : Output.deferred (cancelled a w v abandon retry) =
      Output.deferred a + (if abandon then 1 else 0) := by
  unfold cancelled
  cases v.cancellation_notified <;> simp only [Bool.false_eq_true, ↓reduceIte, deferred_emit, cancelledMid_deferred]

theorem cancelled_outstanding (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon retry : Bool) : (cancelled a w v abandon retry).qpack.outstanding = a.qpack.outstanding := by
  unfold cancelled
  cases v.cancellation_notified <;> simp [Http3Engine.emit, cancelledMid_outstanding]

theorem cancelled_closed (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon retry : Bool) : (cancelled a w v abandon retry).closed = a.closed := by
  unfold cancelled cancelledMid oweFeedback
  cases v.cancellation_notified <;> cases v.sending_open <;> cases abandon <;>
    simp [Http3Engine.emit, Http3Engine.putStream]

/-- `receiveFinish` of a server's request row still receiving, which has
taken nothing: `cancelled`. -/
theorem finish_request_eq (server : c.role = .server) {w : Nat} {v : fictionet_engine_http3.Row}
    (hs : a.streams w = some (row v)) (hk : kind v.kind = .request) (ho : v.receiving_open = true)
    (hab : v.receiving_abandoned = false) (hpe : pendingOf v.pending = []) (retry : Bool)
    (hretry : retry = true ↔ c.http.idempotent []) :
    Http3Engine.receiveFinish c a w =
      cancelled a w v (decide (Http3Engine.DecoderRequired c) && !v.decoding_abandoned) retry := by
  classical
  have hkr : (row v).kind = .request := by simpa [row] using hk
  have hfin : Http3Engine.receiveFinish c a w = Http3Engine.processFinish c a w (row v) := by
    simp [Http3Engine.receiveFinish, hs, row, ho, pending_empty hpe]
  rw [hfin]
  have hpf : Http3Engine.processFinish c a w (row v) =
      Http3Engine.cancelStream c (Http3Engine.putStream a w { row v with receivingOpen := false }) w
        .requestIncomplete := by
    unfold Http3Engine.processFinish
    simp [hkr, hk, row, ho, hab, Http3Engine.ReceivingResponse, server]
  rw [hpf]
  have hid : decide (c.http.idempotent []) = retry := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hretry]
  have hne : (Http3Engine.Error.requestIncomplete == Http3Engine.Error.requestRejected) = false := by
    decide
  unfold Http3Engine.cancelStream cancelled cancelledMid cancelRow Http3Engine.abandon oweFeedback
  cases hsend : v.sending_open <;> cases hnot : v.cancellation_notified <;>
    cases hda : v.decoding_abandoned <;>
    by_cases ht : (Http3Engine.settingsValues c.localSettings).table = 0 <;>
    simp [Http3Engine.putStream, server, hsend, hnot, hda, ht, row, hid, hne, Http3Engine.RetrySafe, Http3Engine.emit,
      floor_cancelled, floor_nil, Http3Engine.DecoderRequired, hab] <;>
    (try split_ifs) <;> simp_all

/-- The charge of `cancelled`: a RESET_STREAM for an open sending half and an
owed Stream Cancellation are mandatory, and the notice is one notification. -/
theorem cancelled_charge (h : Core c s a) {w : Nat} {v : fictionet_engine_http3.Row} {abandon retry : Bool}
    (ch : fictionet_engine_http3.Charge)
    (hA : ch.application = s.charge.application ∧ ch.application_items = s.charge.application_items)
    (hM : ch.mandatory.val = s.charge.mandatory.val + (if v.sending_open then 1 else 0) +
      (if abandon then 1 else 0))
    (hU : ch.upper.val = s.charge.upper.val + (if v.cancellation_notified then 0 else 1) ∧
      ch.upper_items.val = s.charge.upper_items.val + (if v.cancellation_notified then 0 else 1)) :
    ChargeOf ch (cancelled a w v abandon retry) := by
  have hq := h.unfilled.qpack
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cancelled_lower, hA.1, h.application]
    cases v.sending_open <;> simp [app_snoc, Output.Mandatory]
  · rw [cancelled_lower, cancelled_deferred, hM, h.mandatory]
    cases v.sending_open <;> cases abandon <;> simp [man_snoc, Output.Mandatory, Output.lower] <;> omega
  · rw [cancelled_upper, hU.1, h.upperCharge]
    cases v.cancellation_notified <;> simp [Output.upper]
  · rw [cancelled_outstanding, hq]; simp [Http3Engine.outstandingStorage]
  · rw [cancelled_lower, hA.2, h.applicationItems]
    cases v.sending_open <;> simp [items_snoc, Output.Mandatory]
  · rw [cancelled_upper, hU.2, h.upperItems]
    cases v.cancellation_notified <;> simp

/-- `commit` of `Cancel`: the row, then the RESET_STREAM, the owed Stream
Cancellation and the notice, each when due. -/
theorem cancel_commit (h : Core c s a) (rs : Entries) (hrs : Http3Rows.Holds s.rows rs)
    (hnd : (rs.map (·.1.val)).Nodup) (hids : a.streamIds = rs.map (·.1.val))
    (hst : ∀ id, a.streams id = lookup rs id) (k : Usize) (hk : k.val < rs.length)
    (hreq : kind rs[k.val].2.kind = .request) (abandon : Bool)
    (fit : Output.Bounded (capacity s.config)
      (cancelled a rs[k.val].1.val rs[k.val].2 abandon s.config.idempotent_empty)) :
    ∃ s', Http3.cancel s k rs[k.val].1 (cancelRow rs[k.val].2 abandon) rs[k.val].2.sending_open
        (!rs[k.val].2.cancellation_notified) abandon = ok s' ∧ s'.config = s.config ∧
      Core c s' (cancelled a rs[k.val].1.val rs[k.val].2 abandon s.config.idempotent_empty) := by
  set v := rs[k.val].2 with hv
  set w := rs[k.val].1 with hw
  have hold : a.streams w.val = some (row v) := by rw [hst]; exact lookup_at rs hnd k.val hk
  obtain ⟨_, hloc, _⟩ := h.requestsOpen _ _ hold (by simpa [row] using hreq)
  obtain ⟨r', hr', h1⟩ := set_core h rs hrs hnd hids hst k hk (cancelRow v abandon)
    (by simp [cancelRow, hv]) (fun _ e => by simp [cancelRow] at e)
    (fun hl => by rw [← hw] at hl; rw [hloc] at hl; cases hl) (fun hp => by simp [cancelRow] at hp)
    (by simp [cancelRow, PendingValid])
  obtain ⟨fA, fM, fU, _, fAI, fUI⟩ := fit
  rw [cancelled_lower] at fA fAI
  rw [cancelled_lower, cancelled_deferred] at fM
  rw [cancelled_upper] at fU fUI
  -- the RESET_STREAM of an open sending half
  have step2 : ∃ s2, (if v.sending_open then
        Http3.command { s with rows := r' } (.Reset w .RequestIncomplete) else ok { s with rows := r' }) = ok s2 ∧
      s2.config = s.config ∧
      Core c s2 (if v.sending_open then
        Http3Engine.emit (Http3Engine.putStream a w.val (row (cancelRow v abandon))) [.reset w.val .requestIncomplete] []
        else Http3Engine.putStream a w.val (row (cancelRow v abandon))) := by
    cases hsend : v.sending_open
    · exact ⟨_, rfl, rfl, h1⟩
    · simp only [hsend, ↓reduceIte] at fA fM fAI
      obtain ⟨s2, hs2, hc2, h2⟩ := command_core h1 (.Reset w .RequestIncomplete)
        ⟨by simpa [Http3Engine.putStream, lower, error] using fA,
         by
          rw [deferred_putStream]
          simp only [Http3Engine.putStream, lower, error] at fM ⊢
          cases abandon <;> simp at fM <;> omega,
         by simpa [Http3Engine.putStream, lower, error] using fAI⟩
        (fun _ => rfl)
      exact ⟨s2, by simpa using hs2, hc2, by simpa [lower, error] using h2⟩
  obtain ⟨s2, hs2, hc2, h2⟩ := step2
  -- the owed Stream Cancellation
  have step3 : ∃ s3, (if abandon then Http3.owe_cancellation s2 w else ok s2) = ok s3 ∧
      s3.config = s.config ∧ Core c s3 (cancelledMid a w.val v abandon) := by
    unfold cancelledMid
    cases abandon
    · exact ⟨s2, rfl, hc2, by simpa using h2⟩
    · simp only [↓reduceIte] at fM
      obtain ⟨s3, hs3, hc3, h3⟩ := owe_core h2 w (by
        rw [hc2]
        cases hsend : v.sending_open <;>
          simp only [hsend, ↓reduceIte, Bool.false_eq_true, List.append_nil] at fM ⊢ <;>
          simp only [deferred_emit, deferred_putStream] at fM ⊢ <;>
          simp only [Http3Engine.emit, Http3Engine.putStream] at fM ⊢ <;>
          omega)
      exact ⟨s3, hs3, by rw [hc3, hc2], by simpa using h3⟩
  obtain ⟨s3, hs3, hc3, h3⟩ := step3
  -- the notice
  have step4 : ∃ s4, (if !v.cancellation_notified then
        Http3.notify s3 (.Cancelled w .RequestIncomplete s3.config.idempotent_empty) else ok s3) = ok s4 ∧
      s4.config = s.config ∧ Core c s4 (cancelled a w.val v abandon s.config.idempotent_empty) := by
    unfold cancelled
    cases hn : v.cancellation_notified
    · simp only [hn, ↓reduceIte] at fU fUI
      obtain ⟨s4, hs4, hc4, h4⟩ := notify_core h3 (.Cancelled w .RequestIncomplete s3.config.idempotent_empty)
        (by
          rw [hc3, cancelledMid_upper]
          exact ⟨by simpa [upper, error] using fU, by simpa using fUI⟩)
      refine ⟨s4, by simpa using hs4, by rw [hc4, hc3], ?_⟩
      simpa [hn, upper, error, hc3] using h4
    · exact ⟨s3, by simp, hc3, by simpa [hn] using h3⟩
  obtain ⟨s4, hs4, hc4, h4⟩ := step4
  refine ⟨s4, ?_, hc4, h4⟩
  unfold Http3.cancel
  rw [hr', bind_ok, hs2, bind_ok, hs3, bind_ok]
  exact hs4

/-- `prepare_cancel`: the `Cancel` transition and its charge. -/
theorem prepare_cancel_spec (h : Rel c s a) (k : Usize) (w : U64) (v : fictionet_engine_http3.Row) :
    ∃ ch, Http3.prepare_cancel s k w v = ok (.Cancel k w
        (cancelRow v (s.config.decoder_required && !v.decoding_abandoned)) v.sending_open
        (!v.cancellation_notified) (s.config.decoder_required && !v.decoding_abandoned), ch) ∧
      (ch.application = s.charge.application ∧ ch.application_items = s.charge.application_items) ∧
      ch.mandatory.val = s.charge.mandatory.val + (if v.sending_open then 1 else 0) +
        (if s.config.decoder_required && !v.decoding_abandoned then 1 else 0) ∧
      (ch.upper.val = s.charge.upper.val + (if v.cancellation_notified then 0 else 1) ∧
        ch.upper_items.val = s.charge.upper_items.val + (if v.cancellation_notified then 0 else 1)) := by
  obtain ⟨_, hm, hu⟩ := bounded_lt h
  have hui := (items_lt h).2
  set ab := s.config.decoder_required && !v.decoding_abandoned with hab
  obtain ⟨m1, hm1, hm1v⟩ := u64_add (if v.sending_open then 1#u64 else 0#u64) (if ab then 1#u64 else 0#u64)
    (by cases v.sending_open <;> cases ab <;> simp)
  obtain ⟨m2, hm2, hm2v⟩ := u64_add s.charge.mandatory m1
    (by rw [hm1v]; cases v.sending_open <;> cases ab <;> simp <;> omega)
  obtain ⟨u, hu', huv⟩ := u64_add s.charge.upper (if !v.cancellation_notified then 1#u64 else 0#u64)
    (by cases v.cancellation_notified <;> simp <;> omega)
  obtain ⟨y, hy, hyv⟩ := u64_add s.charge.upper_items (if !v.cancellation_notified then 1#u64 else 0#u64)
    (by cases v.cancellation_notified <;> simp <;> omega)
  refine ⟨{ s.charge with mandatory := m2, upper := u, upper_items := y }, ?_, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · unfold Http3.prepare_cancel
    simp only [one_if_spec, bind_ok]
    have e1 : (s.config.decoder_required && decide ¬v.decoding_abandoned = true) = ab := by
      rw [hab]; cases v.decoding_abandoned <;> simp
    have e2 : (decide ¬v.cancellation_notified = true) = !v.cancellation_notified := by
      cases v.cancellation_notified <;> simp
    simp only [e1, e2, hm1, bind_ok, hm2, hu', hy]
    simp [cancelRow]
  · show m2.val = _
    rw [hm2v, hm1v]; cases v.sending_open <;> cases ab <;> simp
  · show u.val = _
    rw [huv]; cases v.cancellation_notified <;> simp
  · show y.val = _
    rw [hyv]; cases v.cancellation_notified <;> simp

/-! ## RESET_STREAM -/

/-- The row after RESET_STREAM: the receiving half ends, abandoned. -/
def abortRow (v : fictionet_engine_http3.Row) (abandon : Bool) : fictionet_engine_http3.Row :=
  { v with
    receiving_open := false, receiving_abandoned := true,
    decoding_abandoned := v.decoding_abandoned || abandon, pending := .Empty }

/-- The spec state after RESET_STREAM on a server's request row `w`, before
the notice. -/
def abortedMid (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row) (abandon : Bool) :
    Http3Engine.Connection :=
  let a1 := Http3Engine.putStream a w (row (abortRow v abandon))
  if abandon then oweFeedback a1 w else a1

/-- The spec state after RESET_STREAM on a server's request row `w`. -/
def aborted (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row) (abandon : Bool) :
    Http3Engine.Connection :=
  Http3Engine.emit (abortedMid a w v abandon) [] [.requestAborted w]

theorem abortedMid_lower (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon : Bool) : (abortedMid a w v abandon).lower = a.lower := by
  unfold abortedMid oweFeedback; cases abandon <;> simp [Http3Engine.putStream]

theorem abortedMid_upper (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon : Bool) : (abortedMid a w v abandon).upper = a.upper := by
  unfold abortedMid oweFeedback; cases abandon <;> simp [Http3Engine.putStream]

theorem abortedMid_deferred (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon : Bool) : Output.deferred (abortedMid a w v abandon) =
      Output.deferred a + (if abandon then 1 else 0) := by
  unfold abortedMid
  cases abandon <;> simp only [Bool.false_eq_true, ↓reduceIte, deferred_owe, deferred_putStream, Nat.add_zero]

theorem abortedMid_outstanding (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon : Bool) : (abortedMid a w v abandon).qpack.outstanding = a.qpack.outstanding := by
  unfold abortedMid oweFeedback; cases abandon <;> simp [Http3Engine.putStream]

theorem aborted_closed (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon : Bool) : (aborted a w v abandon).closed = a.closed := by
  unfold aborted abortedMid oweFeedback; cases abandon <;> simp [Http3Engine.emit, Http3Engine.putStream]

/-- `receiveReset` of a server's request row still receiving, which has
taken nothing: `aborted`. -/
theorem reset_request_eq (server : c.role = .server) {w : Nat} {v : fictionet_engine_http3.Row}
    (hs : a.streams w = some (row v)) (hk : kind v.kind = .request) (ho : v.receiving_open = true)
    (hab : v.receiving_abandoned = false) (err : Http3Engine.Error) :
    Http3Engine.receiveReset c a w err =
      aborted a w v (decide (Http3Engine.DecoderRequired c) && !v.decoding_abandoned) := by
  classical
  have hkr : (row v).kind = .request := by simpa [row] using hk
  unfold Http3Engine.receiveReset aborted abortedMid abortRow Http3Engine.abandon oweFeedback
  cases hda : v.decoding_abandoned <;>
    by_cases ht : (Http3Engine.settingsValues c.localSettings).table = 0 <;>
    simp [hs, hkr, row, ho, hab, server, hda, ht, Http3Engine.putStream, Http3Engine.emit,
      floor_aborted, Http3Engine.DecoderRequired] <;>
    (try split_ifs) <;> simp_all

theorem aborted_charge (h : Core c s a) {w : Nat} {v : fictionet_engine_http3.Row} {abandon : Bool}
    (ch : fictionet_engine_http3.Charge)
    (hA : ch.application = s.charge.application ∧ ch.application_items = s.charge.application_items)
    (hM : ch.mandatory.val = s.charge.mandatory.val + (if abandon then 1 else 0))
    (hU : ch.upper.val = s.charge.upper.val + 1 ∧ ch.upper_items.val = s.charge.upper_items.val + 1) :
    ChargeOf ch (aborted a w v abandon) := by
  have hq := h.unfilled.qpack
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [aborted, Http3Engine.emit, List.append_nil, abortedMid_lower, hA, h.application]
  · simp only [aborted, deferred_emit, abortedMid_deferred]
    simp only [Http3Engine.emit, List.append_nil, abortedMid_lower, hM, h.mandatory]
    omega
  · simp only [aborted, Http3Engine.emit, abortedMid_upper, hU, h.upperCharge]
    simp [Output.upper]
  · simp only [aborted, Http3Engine.emit, abortedMid_outstanding]
    rw [hq]; simp [Http3Engine.outstandingStorage]
  · simp only [aborted, Http3Engine.emit, List.append_nil, abortedMid_lower, hA, h.applicationItems]
  · simp only [aborted, Http3Engine.emit, abortedMid_upper, hU, h.upperItems]
    simp

theorem abort_commit (h : Core c s a) (rs : Entries) (hrs : Http3Rows.Holds s.rows rs)
    (hnd : (rs.map (·.1.val)).Nodup) (hids : a.streamIds = rs.map (·.1.val))
    (hst : ∀ id, a.streams id = lookup rs id) (k : Usize) (hk : k.val < rs.length)
    (hreq : kind rs[k.val].2.kind = .request) (abandon : Bool)
    (fit : Output.Bounded (capacity s.config) (aborted a rs[k.val].1.val rs[k.val].2 abandon)) :
    ∃ s', Http3.abort s k rs[k.val].1 (abortRow rs[k.val].2 abandon) abandon = ok s' ∧
      s'.config = s.config ∧ Core c s' (aborted a rs[k.val].1.val rs[k.val].2 abandon) := by
  set v := rs[k.val].2 with hv
  set w := rs[k.val].1 with hw
  have hold : a.streams w.val = some (row v) := by rw [hst]; exact lookup_at rs hnd k.val hk
  obtain ⟨_, hloc, _⟩ := h.requestsOpen _ _ hold (by simpa [row] using hreq)
  obtain ⟨r', hr', h1⟩ := set_core h rs hrs hnd hids hst k hk (abortRow v abandon)
    (by simp [abortRow, hv]) (fun _ e => by simp [abortRow] at e)
    (fun hl => by rw [← hw] at hl; rw [hloc] at hl; cases hl) (fun hp => by simp [abortRow] at hp)
    (by simp [abortRow, PendingValid])
  obtain ⟨_, fM, fU, _, _, fUI⟩ := fit
  simp only [aborted, deferred_emit, abortedMid_deferred] at fM
  simp only [aborted, Http3Engine.emit, List.append_nil, abortedMid_lower, abortedMid_upper] at fM fU fUI
  have step2 : ∃ s2, (if abandon then Http3.owe_cancellation { s with rows := r' } w
        else ok { s with rows := r' }) = ok s2 ∧ s2.config = s.config ∧
      Core c s2 (abortedMid a w.val v abandon) := by
    unfold abortedMid
    cases abandon
    · exact ⟨_, rfl, rfl, by simpa using h1⟩
    · simp only [↓reduceIte] at fM
      obtain ⟨s2, hs2, hc2, h2⟩ := owe_core h1 w (by
        rw [deferred_putStream]; simp only [Http3Engine.putStream]; omega)
      exact ⟨s2, hs2, hc2, by simpa using h2⟩
  obtain ⟨s2, hs2, hc2, h2⟩ := step2
  obtain ⟨s3, hs3, hc3, h3⟩ := notify_core h2 (.RequestAborted w) (by
    rw [hc2, abortedMid_upper]
    exact ⟨by simpa [upper] using fU, by simpa using fUI⟩)
  refine ⟨s3, ?_, by rw [hc3, hc2], by simpa [aborted, upper] using h3⟩
  unfold Http3.abort
  rw [hr', bind_ok, hs2, bind_ok]
  exact hs3

/-- `prepare_abort`: the `Abort` transition and its charge. -/
theorem prepare_abort_spec (h : Rel c s a) (k : Usize) (w : U64) (v : fictionet_engine_http3.Row) :
    ∃ ch, Http3.prepare_abort s k w v = ok (.Abort k w
        (abortRow v (s.config.decoder_required && !v.decoding_abandoned))
        (s.config.decoder_required && !v.decoding_abandoned), ch) ∧
      (ch.application = s.charge.application ∧ ch.application_items = s.charge.application_items) ∧
      ch.mandatory.val = s.charge.mandatory.val +
        (if s.config.decoder_required && !v.decoding_abandoned then 1 else 0) ∧
      (ch.upper.val = s.charge.upper.val + 1 ∧ ch.upper_items.val = s.charge.upper_items.val + 1) := by
  obtain ⟨_, hm, hu⟩ := bounded_lt h
  have hui := (items_lt h).2
  set ab := s.config.decoder_required && !v.decoding_abandoned with hab
  obtain ⟨m, hm', hmv⟩ := u64_add s.charge.mandatory (if ab then 1#u64 else 0#u64)
    (by cases ab <;> simp <;> omega)
  obtain ⟨u, hu', huv⟩ := u64_add s.charge.upper 1#u64 (by simp; omega)
  obtain ⟨y, hy, hyv⟩ := u64_add s.charge.upper_items 1#u64 (by simp; omega)
  refine ⟨{ s.charge with mandatory := m, upper := u, upper_items := y }, ?_, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · unfold Http3.prepare_abort
    simp only [one_if_spec, bind_ok]
    have e1 : (s.config.decoder_required && decide ¬v.decoding_abandoned = true) = ab := by
      rw [hab]; cases v.decoding_abandoned <;> simp
    simp only [e1, hm', bind_ok, hu', hy]
    simp [abortRow]
  · show m.val = _
    rw [hmv]; cases ab <;> simp
  · show u.val = _
    rw [huv]; simp
  · show y.val = _
    rw [hyv]; simp

end Http3EngineRefines
