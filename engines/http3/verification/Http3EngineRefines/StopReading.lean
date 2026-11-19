import Http3EngineRefines.Terminal
import Http3EngineRefines.Retire

/-! # A server stops reading a request

Both sides of `prepare_live` for `stopReading` (`CoreStep.stopReading`, RFC
9114 section 4.1.1): a server may stop reading a request it still receives
without aborting its response. STOP_SENDING carries H3_NO_ERROR, the row's
receiving half ends, and the decoder owes a Stream Cancellation when the
dynamic table is in use (`abandon`, RFC 9204 section 4.4.2). On a client, on
a stream with no row, on a row that is not a request, or on a request no
longer receiving there is no spec step, and `prepare` refuses. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-- The row after `stopReading`: the receiving half ends. -/
def stopRow (v : fictionet_engine_http3.Row) (abandon : Bool) : fictionet_engine_http3.Row :=
  { v with receiving_open := false, decoding_abandoned := v.decoding_abandoned || abandon, pending := .Empty }

/-- The spec state after `stopReading` on request row `w`, before the
STOP_SENDING. -/
def stoppedMid (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row) (abandon : Bool) :
    Http3Engine.Connection :=
  let a1 := Http3Engine.putStream a w (row (stopRow v abandon))
  if abandon then oweFeedback a1 w else a1

/-- The spec state after `stopReading` on request row `w`. -/
def stopped (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row) (abandon : Bool) :
    Http3Engine.Connection :=
  Http3Engine.emit (stoppedMid a w v abandon) [.stop w .noError] []

theorem stoppedMid_lower (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon : Bool) : (stoppedMid a w v abandon).lower = a.lower := by
  unfold stoppedMid oweFeedback; cases abandon <;> simp [Http3Engine.putStream]

theorem stoppedMid_upper (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon : Bool) : (stoppedMid a w v abandon).upper = a.upper := by
  unfold stoppedMid oweFeedback; cases abandon <;> simp [Http3Engine.putStream]

theorem stoppedMid_deferred (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon : Bool) : Output.deferred (stoppedMid a w v abandon) =
      Output.deferred a + (if abandon then 1 else 0) := by
  unfold stoppedMid
  cases abandon <;> simp only [Bool.false_eq_true, ↓reduceIte, deferred_owe, deferred_putStream, Nat.add_zero]

theorem stoppedMid_outstanding (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon : Bool) : (stoppedMid a w v abandon).qpack.outstanding = a.qpack.outstanding := by
  unfold stoppedMid oweFeedback; cases abandon <;> simp [Http3Engine.putStream]

theorem stopped_closed (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon : Bool) : (stopped a w v abandon).closed = a.closed := by
  unfold stopped stoppedMid oweFeedback; cases abandon <;> simp [Http3Engine.emit, Http3Engine.putStream]

/-- `stopReading` of a server's request row still receiving: `stopped`. -/
theorem stop_reading_eq (server : c.role = .server) {w : Nat} {v : fictionet_engine_http3.Row}
    (hs : a.streams w = some (row v)) (hk : kind v.kind = .request) (ho : v.receiving_open = true) :
    Http3Engine.stopReading c a w =
      some (stopped a w v (decide (Http3Engine.DecoderRequired c) && !v.decoding_abandoned)) := by
  classical
  have hkr : (row v).kind = .request := by simpa [row] using hk
  unfold Http3Engine.stopReading stopped stoppedMid stopRow Http3Engine.abandon oweFeedback
  cases hda : v.decoding_abandoned <;>
    by_cases ht : (Http3Engine.settingsValues c.localSettings).table = 0 <;>
    simp [hs, hkr, row, ho, server, hda, ht, Http3Engine.putStream, Http3Engine.emit,
      floor_nil, Http3Engine.DecoderRequired] <;>
    (try split_ifs) <;> simp_all

/-- The charge of `stopped`: the STOP_SENDING and an owed Stream
Cancellation are mandatory; nothing is notified. -/
theorem stopped_charge (h : Core c s a) {w : Nat} {v : fictionet_engine_http3.Row} {abandon : Bool}
    (ch : fictionet_engine_http3.Charge)
    (hA : ch.application = s.charge.application ∧ ch.application_items = s.charge.application_items)
    (hM : ch.mandatory.val = s.charge.mandatory.val + (1 + if abandon then 1 else 0))
    (hU : ch.upper = s.charge.upper ∧ ch.upper_items = s.charge.upper_items) :
    ChargeOf ch (stopped a w v abandon) := by
  have hq := h.unfilled.qpack
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [stopped, Http3Engine.emit, stoppedMid_lower, hA, h.application]
    simp [app_snoc, Output.Mandatory]
  · simp only [stopped, deferred_emit, stoppedMid_deferred]
    simp only [Http3Engine.emit, stoppedMid_lower, hM, h.mandatory]
    cases abandon <;> simp [man_snoc, Output.Mandatory, Output.lower] <;> omega
  · simp only [stopped, Http3Engine.emit, List.append_nil, stoppedMid_upper, hU, h.upperCharge]
  · simp only [stopped, Http3Engine.emit, stoppedMid_outstanding]
    rw [hq]; simp [Http3Engine.outstandingStorage]
  · simp only [stopped, Http3Engine.emit, stoppedMid_lower, hA, h.applicationItems]
    simp [items_snoc, Output.Mandatory]
  · simp only [stopped, Http3Engine.emit, List.append_nil, stoppedMid_upper, hU, h.upperItems]

/-- `commit` of `StopReading`: the row, the owed Stream Cancellation when
due, then the STOP_SENDING. -/
theorem stop_reading_commit (h : Core c s a) (rs : Entries) (hrs : Http3Rows.Holds s.rows rs)
    (hnd : (rs.map (·.1.val)).Nodup) (hids : a.streamIds = rs.map (·.1.val))
    (hst : ∀ id, a.streams id = lookup rs id) (k : Usize) (hk : k.val < rs.length)
    (hreq : kind rs[k.val].2.kind = .request) (abandon : Bool)
    (fit : Output.Bounded (capacity s.config) (stopped a rs[k.val].1.val rs[k.val].2 abandon)) :
    ∃ s', Http3.stop_reading s k rs[k.val].1 (stopRow rs[k.val].2 abandon) abandon = ok s' ∧
      s'.config = s.config ∧ Core c s' (stopped a rs[k.val].1.val rs[k.val].2 abandon) := by
  set v := rs[k.val].2 with hv
  set w := rs[k.val].1 with hw
  have hold : a.streams w.val = some (row v) := by rw [hst]; exact lookup_at rs hnd k.val hk
  obtain ⟨_, hloc, _⟩ := h.requestsOpen _ _ hold (by simpa [row] using hreq)
  obtain ⟨r', hr', h1⟩ := set_core h rs hrs hnd hids hst k hk (stopRow v abandon)
    (by simp [stopRow, hv]) (fun _ e => by simp [stopRow] at e)
    (fun hl => by rw [← hw] at hl; rw [hloc] at hl; cases hl) (fun hp => by simp [stopRow] at hp)
    (by simp [stopRow, PendingValid])
  obtain ⟨fA, fM, _, _, fAI, _⟩ := fit
  simp only [stopped, deferred_emit, stoppedMid_deferred] at fM
  simp only [stopped, Http3Engine.emit, stoppedMid_lower] at fA fM fAI
  have step2 : ∃ s2, (if abandon then Http3.owe_cancellation { s with rows := r' } w
        else ok { s with rows := r' }) = ok s2 ∧ s2.config = s.config ∧
      Core c s2 (stoppedMid a w.val v abandon) := by
    unfold stoppedMid
    cases abandon
    · exact ⟨_, rfl, rfl, by simpa using h1⟩
    · simp only [↓reduceIte] at fM
      obtain ⟨s2, hs2, hc2, h2⟩ := owe_core h1 w (by
        rw [deferred_putStream]
        simp only [Http3Engine.putStream]
        have := man_snoc a.lower (.stop w.val .noError)
        omega)
      exact ⟨s2, hs2, hc2, by simpa using h2⟩
  obtain ⟨s2, hs2, hc2, h2⟩ := step2
  obtain ⟨s3, hs3, hc3, h3⟩ := command_core h2 (.Stop w .NoError)
    ⟨by
      rw [hc2, stoppedMid_lower]
      simpa [lower, error] using fA,
     by
      rw [hc2, stoppedMid_lower, stoppedMid_deferred]
      simpa [lower, error] using fM,
     by
      rw [hc2, stoppedMid_lower]
      simpa [lower, error] using fAI⟩
    (fun _ => rfl)
  refine ⟨s3, ?_, by rw [hc3, hc2], by simpa [stopped, lower, error] using h3⟩
  unfold Http3.stop_reading
  rw [hr', bind_ok, hs2, bind_ok]
  exact hs3

/-- No `stopReading` step on this stream. -/
theorem stop_reading_none {w : Nat} (hn : Http3Engine.stopReading c a w = none) :
    Prepared c s a (.stopReading w) none := by
  refine none_of (fun a' hc => ?_) (by simp) (by simp)
  cases hc with
  | stopReading _ _ valid => rw [hn] at valid; cases valid

/-- The step `prepare` takes when a server stops reading a request it still
receives, with its successor named: `stopped`. -/
theorem stop_reading_some (h : Rel c s a) (closed : a.closed = false) (server : c.role = .server) (w : U64)
    {v : fictionet_engine_http3.Row} (hs : a.streams w.val = some (row v)) (hr : kind v.kind = .request)
    (hro : v.receiving_open = true) (ready : Http3Engine.InputReady c a (.stopReading w.val)) :
    ∃ t ch, Http3.prepare_live s (.StopReading w) = ok (some (t, ch)) ∧
      Http3Engine.Step c a (.stopReading w.val)
        (stopped a w.val v (s.config.decoder_required && !v.decoding_abandoned)) ∧
      ChargeOf ch (stopped a w.val v (s.config.decoder_required && !v.decoding_abandoned)) ∧
      (Within ch (capacity s.config) → ∃ s', Http3.commit s t = ok s' ∧ s'.config = s.config ∧
        Rel c s' (stopped a w.val v (s.config.decoder_required && !v.decoding_abandoned))) := by
  simp only [Http3.prepare_live, Http3.prepare_stop_reading, is_server_spec h.toCore, bind_ok, server,
    decide_true, ↓reduceIte]
  obtain ⟨rs, o, hrs, hids, hnd, hst, ho, hm⟩ := find_row h.toCore w
  rw [ho, bind_ok]
  cases o with
  | none => rw [hm.1] at hs; cases hs
  | some k =>
    obtain ⟨hk, hw, hs'⟩ := hm
    have hv : rs[k.val].2 = v := row_inj (Option.some.inj (hs'.symm.trans hs))
    have hr' : kind rs[k.val].2.kind = .request := by rw [hv]; exact hr
    simp only [Http3Rows.get_spec _ s.rows rs hrs k hk, bind_ok, is_request_spec, hr', decide_true, ↓reduceIte]
    simp only [hv, hro, ↓reduceIte]
    set ab := s.config.decoder_required && !v.decoding_abandoned with hab
    have heq := stop_reading_eq server hs hr hro
    rw [← h.config.decoder] at heq
    have cstep := Http3Engine.CoreStep.stopReading (c := c) a _ w.val heq
    obtain ⟨i1, hi1, hi1v⟩ := u64_add 1#u64 (if ab then 1#u64 else 0#u64) (by cases ab <;> simp)
    obtain ⟨_, hm, _⟩ := bounded_lt h
    obtain ⟨i2, hi2, hi2v⟩ := u64_add s.charge.mandatory i1
      (by rw [hi1v]; cases ab <;> simp <;> omega)
    have e1 : (s.config.decoder_required && decide ¬v.decoding_abandoned = true) = ab := by
      rw [hab]; cases v.decoding_abandoned <;> simp
    refine ⟨.StopReading k w (stopRow v ab) ab, { s.charge with mandatory := i2 }, ?_,
      step_core h.toCore closed ready cstep (Or.inl (by rw [stopped_closed]; exact closed)),
      stopped_charge h.toCore _ ⟨rfl, rfl⟩ (by show i2.val = _; rw [hi2v, hi1v]; cases ab <;> simp) ⟨rfl, rfl⟩,
      fun wi => ?_⟩
    · simp only [one_if_spec, bind_ok, e1, hi1, hi2]
      simp [stopRow]
    · have b := (within_iff (stopped_charge h.toCore (ch := { s.charge with mandatory := i2 }) (w := w.val)
        (v := v) (abandon := ab) ⟨rfl, rfl⟩ (by show i2.val = _; rw [hi2v, hi1v]; cases ab <;> simp) ⟨rfl, rfl⟩)).mp wi
      obtain ⟨s', hs'', hc', hr''⟩ := stop_reading_commit h.toCore rs hrs hnd hids hst k hk hr' ab
        (by rw [hw, hv]; exact b)
      rw [hw, hv] at hs'' hr''
      exact ⟨s', by simp only [Http3.commit]; exact hs'', hc', ⟨hr'', by rw [hc']; exact b⟩⟩

theorem live_stop_reading (h : Rel c s a) (closed : a.closed = false) (w : U64)
    (ready : Http3Engine.InputReady c a (.stopReading w.val)) :
    ∃ o, Http3.prepare_live s (.StopReading w) = ok o ∧ Prepared c s a (.stopReading w.val) o := by
  by_cases taken : c.role = .server ∧ ∃ v, a.streams w.val = some (row v) ∧ kind v.kind = .request ∧
      v.receiving_open = true
  · obtain ⟨server, v, hs, hr, hro⟩ := taken
    obtain ⟨t, ch, hp, st, chg, cm⟩ := stop_reading_some h closed server w hs hr hro ready
    exact ⟨_, hp, _, st, chg, cm⟩
  simp only [Http3.prepare_live, Http3.prepare_stop_reading, is_server_spec h.toCore, bind_ok]
  by_cases server : c.role = .server
  case neg =>
    simp only [server, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨none, rfl, stop_reading_none ?_⟩
    simp [Http3Engine.stopReading, server]
  simp only [server, decide_true, ↓reduceIte]
  obtain ⟨rs, o, hrs, hids, hnd, hst, ho, hm⟩ := find_row h.toCore w
  rw [ho, bind_ok]
  cases o with
  | none =>
    refine ⟨none, rfl, stop_reading_none ?_⟩
    simp [Http3Engine.stopReading, hm.1]
  | some k =>
    obtain ⟨hk, hw, hs⟩ := hm
    simp only [Http3Rows.get_spec _ s.rows rs hrs k hk, bind_ok, is_request_spec]
    by_cases hr : kind rs[k.val].2.kind = .request
    case neg =>
      simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨none, rfl, stop_reading_none ?_⟩
      simp [Http3Engine.stopReading, hs, row, hr]
    simp only [hr, decide_true, ↓reduceIte]
    cases hro : rs[k.val].2.receiving_open with
    | false =>
      refine ⟨none, by simp, stop_reading_none ?_⟩
      simp [Http3Engine.stopReading, hs, row, hro]
    | true => exact absurd ⟨server, _, hs, hr, hro⟩ taken

#print axioms live_stop_reading

end Http3EngineRefines
