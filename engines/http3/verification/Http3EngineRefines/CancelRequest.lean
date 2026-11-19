import Http3EngineRefines.Terminal
import Http3EngineRefines.Retire

/-! # The application cancels a request

Both sides of `prepare_live` for `cancelRequest` (`CoreStep.cancelRequest`,
`cancelStream`, RFC 9114 sections 4.1.1 and 8). Only a server keeps request
rows here, and this engine processes none yet (`processed` is false on every
row), so `CanCancelRequest` admits only H3_REQUEST_REJECTED, and the request
may be retried (`RetrySafe` with known non-processing). The row ends both
halves and records the rejection (`peerAskedRejected`), RESET_STREAM and
STOP_SENDING go out for the open halves, the application is told once, and
the decoder owes a Stream Cancellation when the dynamic table is in use. Any
other code, a client, a missing row, or a row that is not a request has no
spec step, and `prepare` refuses. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-- The row after `cancelRequest`. -/
def rejectRow (v : fictionet_engine_http3.Row) (abandon : Bool) : fictionet_engine_http3.Row :=
  { v with
    receiving_open := false, sending_open := false, peer_asked_rejected := true,
    cancellation_notified := true, decoding_abandoned := v.decoding_abandoned || abandon,
    pending := .Empty }

/-- The commands of a rejection: RESET_STREAM, then STOP_SENDING, each for
an open half. -/
def rejectLower (w : Nat) (v : fictionet_engine_http3.Row) : List Http3Engine.Lower :=
  (if v.sending_open then [.reset w .requestRejected] else []) ++
    (if v.receiving_open then [.stop w .requestRejected] else [])

/-- The spec state after the row and the RESET_STREAM. -/
def rejected2 (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row) (abandon : Bool) :
    Http3Engine.Connection :=
  let a1 := Http3Engine.putStream a w (row (rejectRow v abandon))
  if v.sending_open then Http3Engine.emit a1 [.reset w .requestRejected] [] else a1

/-- Then the STOP_SENDING. -/
def rejected3 (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row) (abandon : Bool) :
    Http3Engine.Connection :=
  let a2 := rejected2 a w v abandon
  if v.receiving_open then Http3Engine.emit a2 [.stop w .requestRejected] [] else a2

/-- Then the owed Stream Cancellation. -/
def rejected4 (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row) (abandon : Bool) :
    Http3Engine.Connection :=
  if abandon then oweFeedback (rejected3 a w v abandon) w else rejected3 a w v abandon

/-- The spec state after `cancelRequest`: then the notice, unless one was
given. -/
def rejected (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row) (abandon : Bool) :
    Http3Engine.Connection :=
  if v.cancellation_notified then rejected4 a w v abandon
  else Http3Engine.emit (rejected4 a w v abandon) [] [.cancelled w .requestRejected true]

theorem rejected4_parts (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon : Bool) :
    (rejected4 a w v abandon).lower = a.lower ++ rejectLower w v ∧
    (rejected4 a w v abandon).upper = a.upper ∧
    Output.deferred (rejected4 a w v abandon) = Output.deferred a + (if abandon then 1 else 0) ∧
    (rejected4 a w v abandon).qpack.outstanding = a.qpack.outstanding ∧
    (rejected4 a w v abandon).closed = a.closed := by
  unfold rejected4 rejected3 rejected2 rejectLower
  cases v.sending_open <;> cases v.receiving_open <;> cases abandon <;>
    simp [Http3Engine.emit, Http3Engine.putStream, oweFeedback, Output.deferred] <;> omega

theorem rejected_parts (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon : Bool) :
    (rejected a w v abandon).lower = a.lower ++ rejectLower w v ∧
    (rejected a w v abandon).upper =
      a.upper ++ (if v.cancellation_notified then [] else [.cancelled w .requestRejected true]) ∧
    Output.deferred (rejected a w v abandon) = Output.deferred a + (if abandon then 1 else 0) ∧
    (rejected a w v abandon).qpack.outstanding = a.qpack.outstanding ∧
    (rejected a w v abandon).closed = a.closed := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := rejected4_parts a w v abandon
  unfold rejected
  cases v.cancellation_notified
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [Http3Engine.emit, h1]
    · simp [Http3Engine.emit, h2]
    · simp only [Bool.false_eq_true, ↓reduceIte, deferred_emit, h3]
    · simp [Http3Engine.emit, h4]
    · simp [Http3Engine.emit, h5]
  · simp [h1, h2, h3, h4, h5]

/-- `cancelStream` with H3_REQUEST_REJECTED on a server's request row:
`rejected`. -/
theorem cancel_request_eq (server : c.role = .server) {w : Nat} {v : fictionet_engine_http3.Row}
    (hs : a.streams w = some (row v)) (hk : kind v.kind = .request) :
    Http3Engine.cancelStream c a w .requestRejected true =
      rejected a w v (decide (Http3Engine.DecoderRequired c) && !v.decoding_abandoned) := by
  classical
  have hkr : (row v).kind = .request := by simpa [row] using hk
  unfold Http3Engine.cancelStream rejected rejected4 rejected3 rejected2 rejectRow Http3Engine.abandon oweFeedback
  cases hsend : v.sending_open <;> cases hrecv : v.receiving_open <;> cases hnot : v.cancellation_notified <;>
    cases hda : v.decoding_abandoned <;>
    by_cases ht : (Http3Engine.settingsValues c.localSettings).table = 0 <;>
    simp [Http3Engine.putStream, server, hs, hkr, hsend, hrecv, hnot, hda, ht, row, Http3Engine.RetrySafe,
      Http3Engine.emit, floor_cancelled, floor_nil, Http3Engine.DecoderRequired] <;>
    (try split_ifs) <;> simp_all


/-! ## Charges -/

theorem app_reset (l : List Http3Engine.Lower) (w : Nat) (e : Http3Engine.Error) :
    Output.applicationCharge (l ++ [.reset w e]) = Output.applicationCharge l := by
  rw [app_snoc]; simp [Output.Mandatory]

theorem man_reset (l : List Http3Engine.Lower) (w : Nat) (e : Http3Engine.Error) :
    Output.mandatoryCharge (l ++ [.reset w e]) = Output.mandatoryCharge l + 1 := by
  rw [man_snoc]; simp [Output.Mandatory, Output.lower]

theorem app_stop (l : List Http3Engine.Lower) (w : Nat) (e : Http3Engine.Error) :
    Output.applicationCharge (l ++ [.stop w e]) = Output.applicationCharge l := by
  rw [app_snoc]; simp [Output.Mandatory]

theorem man_stop (l : List Http3Engine.Lower) (w : Nat) (e : Http3Engine.Error) :
    Output.mandatoryCharge (l ++ [.stop w e]) = Output.mandatoryCharge l + 1 := by
  rw [man_snoc]; simp [Output.Mandatory, Output.lower]

/-- The commands of a rejection after `l`, and their charge. -/
theorem reject_charges (l : List Http3Engine.Lower) (w : Nat) (v : fictionet_engine_http3.Row) :
    Output.applicationCharge (l ++ rejectLower w v) = Output.applicationCharge l ∧
    Output.mandatoryCharge (l ++ rejectLower w v) = Output.mandatoryCharge l +
      (if v.sending_open then 1 else 0) + (if v.receiving_open then 1 else 0) := by
  unfold rejectLower
  cases v.sending_open <;> cases v.receiving_open
  · simp
  · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, app_stop, man_stop]; constructor <;> simp
  · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, app_reset, man_reset]; constructor <;> simp
  · simp only [↓reduceIte]
    rw [show l ++ ([Http3Engine.Lower.reset w .requestRejected] ++ [.stop w .requestRejected]) =
      (l ++ [.reset w .requestRejected]) ++ [.stop w .requestRejected] by simp]
    rw [app_stop, app_reset, man_stop, man_reset]
    omega

theorem items_reset (l : List Http3Engine.Lower) (w : Nat) (e : Http3Engine.Error) :
    Output.applicationItems (l ++ [.reset w e]) = Output.applicationItems l := by
  rw [items_snoc]; simp [Output.Mandatory]

theorem items_stop (l : List Http3Engine.Lower) (w : Nat) (e : Http3Engine.Error) :
    Output.applicationItems (l ++ [.stop w e]) = Output.applicationItems l := by
  rw [items_snoc]; simp [Output.Mandatory]

/-- A rejection queues no application command. -/
theorem reject_items (l : List Http3Engine.Lower) (w : Nat) (v : fictionet_engine_http3.Row) :
    Output.applicationItems (l ++ rejectLower w v) = Output.applicationItems l := by
  unfold rejectLower
  cases v.sending_open <;> cases v.receiving_open
  · simp
  · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, items_stop]
  · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, items_reset]
  · simp only [↓reduceIte]
    rw [show l ++ ([Http3Engine.Lower.reset w .requestRejected] ++ [.stop w .requestRejected]) =
      (l ++ [.reset w .requestRejected]) ++ [.stop w .requestRejected] by simp]
    rw [items_stop, items_reset]

/-- The charge of `rejected`. -/
theorem rejected_charge (h : Core c s a) {w : Nat} {v : fictionet_engine_http3.Row} {abandon : Bool}
    (ch : fictionet_engine_http3.Charge)
    (hA : ch.application = s.charge.application ∧ ch.application_items = s.charge.application_items)
    (hM : ch.mandatory.val = s.charge.mandatory.val + (if v.sending_open then 1 else 0) +
      (if v.receiving_open then 1 else 0) + (if abandon then 1 else 0))
    (hU : ch.upper.val = s.charge.upper.val + (if v.cancellation_notified then 0 else 1) ∧
      ch.upper_items.val = s.charge.upper_items.val + (if v.cancellation_notified then 0 else 1)) :
    ChargeOf ch (rejected a w v abandon) := by
  have hq := h.unfilled.qpack
  obtain ⟨hl, hu, hd, ho, _⟩ := rejected_parts a w v abandon
  obtain ⟨cA, cM⟩ := reject_charges a.lower w v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl, hA.1, h.application, cA]
  · rw [hl, hd, hM, h.mandatory, cM]
    omega
  · rw [hu, hU.1, h.upperCharge]
    cases v.cancellation_notified <;> simp [Output.upper]
  · rw [ho, hq]; simp [Http3Engine.outstandingStorage]
  · rw [hl, hA.2, h.applicationItems, reject_items]
  · rw [hu, hU.2, h.upperItems]
    cases v.cancellation_notified <;> simp

/-! ## Commit -/

/-- `commit` of `Reject`: the row, the RESET_STREAM and STOP_SENDING of the
open halves, the owed Stream Cancellation and the notice, each when due. -/
theorem reject_commit (h : Core c s a) (rs : Entries) (hrs : Http3Rows.Holds s.rows rs)
    (hnd : (rs.map (·.1.val)).Nodup) (hids : a.streamIds = rs.map (·.1.val))
    (hst : ∀ id, a.streams id = lookup rs id) (k : Usize) (hk : k.val < rs.length)
    (hreq : kind rs[k.val].2.kind = .request) (abandon : Bool)
    (fit : Output.Bounded (capacity s.config) (rejected a rs[k.val].1.val rs[k.val].2 abandon)) :
    ∃ s', Http3.reject s k rs[k.val].1 (rejectRow rs[k.val].2 abandon)
        ⟨rs[k.val].2.sending_open, rs[k.val].2.receiving_open, abandon, !rs[k.val].2.cancellation_notified⟩ =
        ok s' ∧ s'.config = s.config ∧ Core c s' (rejected a rs[k.val].1.val rs[k.val].2 abandon) := by
  set v := rs[k.val].2 with hv
  set w := rs[k.val].1 with hw
  have hold : a.streams w.val = some (row v) := by rw [hst]; exact lookup_at rs hnd k.val hk
  obtain ⟨_, hloc, _⟩ := h.requestsOpen _ _ hold (by simpa [row] using hreq)
  obtain ⟨r', hr', h1⟩ := set_core h rs hrs hnd hids hst k hk (rejectRow v abandon)
    (by simp [rejectRow, hv]) (fun _ e => by simp [rejectRow] at e)
    (fun hl => by rw [← hw] at hl; rw [hloc] at hl; cases hl) (fun hp => by simp [rejectRow] at hp)
    (by simp [rejectRow, PendingValid])
  obtain ⟨fA, fM, fU, _, fAI, fUI⟩ := fit
  obtain ⟨hl, hu, hd, _, _⟩ := rejected_parts a w.val v abandon
  obtain ⟨cA, cM⟩ := reject_charges a.lower w.val v
  rw [hl, cA] at fA
  rw [hl, hd, cM] at fM
  rw [hu] at fU fUI
  rw [hl, reject_items] at fAI
  -- the RESET_STREAM of an open sending half
  have l2 : (rejected2 a w.val v abandon).lower =
      a.lower ++ (if v.sending_open then [.reset w.val .requestRejected] else []) := by
    unfold rejected2; cases v.sending_open <;> simp [Http3Engine.emit, Http3Engine.putStream]
  have d2 : Output.deferred (rejected2 a w.val v abandon) = Output.deferred a := by
    unfold rejected2; cases v.sending_open <;> simp only [deferred_emit, deferred_putStream] <;> rfl
  have step2 : ∃ s2, (if v.sending_open then
        Http3.command { s with rows := r' } (.Reset w .RequestRejected) else ok { s with rows := r' }) = ok s2 ∧
      s2.config = s.config ∧ Core c s2 (rejected2 a w.val v abandon) := by
    unfold rejected2
    cases hsend : v.sending_open
    · exact ⟨_, rfl, rfl, by simpa using h1⟩
    · simp only [hsend, ↓reduceIte] at fM
      have fit2 : Output.applicationCharge ((Http3Engine.putStream a w.val (row (rejectRow v abandon))).lower ++
            [lower c (.Reset w .RequestRejected)]) ≤ (capacity s.config).lower ∧
          Output.mandatoryCharge ((Http3Engine.putStream a w.val (row (rejectRow v abandon))).lower ++
            [lower c (.Reset w .RequestRejected)]) +
            Output.deferred (Http3Engine.putStream a w.val (row (rejectRow v abandon))) ≤
            (capacity s.config).mandatory ∧
          Output.applicationItems ((Http3Engine.putStream a w.val (row (rejectRow v abandon))).lower ++
            [lower c (.Reset w .RequestRejected)]) ≤ (capacity s.config).lowerItems := by
        rw [deferred_putStream]
        simp only [Http3Engine.putStream, lower, error]
        rw [app_reset, man_reset, items_reset]
        exact ⟨fA, by omega, fAI⟩
      obtain ⟨s2, hs2, hc2, h2⟩ := command_core h1 (.Reset w .RequestRejected) fit2 (fun _ => rfl)
      exact ⟨s2, by simpa using hs2, hc2, by simpa [lower, error] using h2⟩
  obtain ⟨s2, hs2, hc2, h2⟩ := step2
  -- the STOP_SENDING of an open receiving half
  have step3 : ∃ s3, (if v.receiving_open then Http3.command s2 (.Stop w .RequestRejected) else ok s2) = ok s3 ∧
      s3.config = s.config ∧ Core c s3 (rejected3 a w.val v abandon) := by
    unfold rejected3
    cases hrecv : v.receiving_open
    · exact ⟨s2, rfl, hc2, by simpa using h2⟩
    · simp only [hrecv, ↓reduceIte] at fM
      have fit3 : Output.applicationCharge ((rejected2 a w.val v abandon).lower ++
            [lower c (.Stop w .RequestRejected)]) ≤ (capacity s2.config).lower ∧
          Output.mandatoryCharge ((rejected2 a w.val v abandon).lower ++ [lower c (.Stop w .RequestRejected)]) +
            Output.deferred (rejected2 a w.val v abandon) ≤ (capacity s2.config).mandatory ∧
          Output.applicationItems ((rejected2 a w.val v abandon).lower ++ [lower c (.Stop w .RequestRejected)]) ≤
            (capacity s2.config).lowerItems := by
        rw [hc2, l2, d2]
        simp only [lower, error]
        rw [app_stop, man_stop, items_stop]
        cases hsend : v.sending_open
        · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
          simp only [hsend, Bool.false_eq_true, ↓reduceIte] at fM
          exact ⟨fA, by omega, fAI⟩
        · simp only [↓reduceIte]
          rw [app_reset, man_reset, items_reset]
          simp only [hsend, ↓reduceIte] at fM
          exact ⟨fA, by omega, fAI⟩
      obtain ⟨s3, hs3, hc3, h3⟩ := command_core h2 (.Stop w .RequestRejected) fit3 (fun _ => rfl)
      exact ⟨s3, by simpa using hs3, by rw [hc3, hc2], by simpa [lower, error] using h3⟩
  obtain ⟨s3, hs3, hc3, h3⟩ := step3
  -- the owed Stream Cancellation
  have step4 : ∃ s4, (if abandon then Http3.owe_cancellation s3 w else ok s3) = ok s4 ∧
      s4.config = s.config ∧ Core c s4 (rejected4 a w.val v abandon) := by
    unfold rejected4
    cases abandon
    · exact ⟨s3, rfl, hc3, by simpa using h3⟩
    · simp only [↓reduceIte] at fM
      have l3 : (rejected3 a w.val v true).lower = a.lower ++ rejectLower w.val v := by
        have := (rejected4_parts a w.val v true).1
        simpa [rejected4, oweFeedback] using this
      have d3 : Output.deferred (rejected3 a w.val v true) = Output.deferred a := by
        have := (rejected4_parts a w.val v true).2.2.1
        simp only [rejected4, ↓reduceIte, deferred_owe] at this
        omega
      obtain ⟨s4, hs4, hc4, h4⟩ := owe_core h3 w (by
        rw [hc3, l3, d3, (reject_charges a.lower w.val v).2]
        omega)
      exact ⟨s4, hs4, by rw [hc4, hc3], by simpa using h4⟩
  obtain ⟨s4, hs4, hc4, h4⟩ := step4
  -- the notice
  have step5 : ∃ s5, (if !v.cancellation_notified then
        Http3.notify s4 (.Cancelled w .RequestRejected true) else ok s4) = ok s5 ∧
      s5.config = s.config ∧ Core c s5 (rejected a w.val v abandon) := by
    unfold rejected
    cases hn : v.cancellation_notified
    · simp only [hn, ↓reduceIte] at fU fUI
      obtain ⟨s5, hs5, hc5, h5⟩ := notify_core h4 (.Cancelled w .RequestRejected true)
        (by
          rw [hc4, (rejected4_parts a w.val v abandon).2.1]
          exact ⟨by simpa [upper, error] using fU, by simpa using fUI⟩)
      exact ⟨s5, by simpa using hs5, by rw [hc5, hc4], by simpa [upper, error] using h5⟩
    · exact ⟨s4, by simp, hc4, by simpa using h4⟩
  obtain ⟨s5, hs5, hc5, h5⟩ := step5
  refine ⟨s5, ?_, hc5, h5⟩
  unfold Http3.reject
  simp only
  rw [hr', bind_ok, hs2, bind_ok, hs3, bind_ok, hs4, bind_ok]
  exact hs5

/-- No `cancelRequest` step for this stream and code. -/
theorem cancel_request_none {w : Nat} {err : Http3Engine.Error}
    (hn : ¬ ∃ r, a.streams w = some r ∧ Http3Engine.CanCancelRequest c r err) :
    Prepared c s a (.cancelRequest w err) none := by
  refine none_of (fun a' hc => ?_) (by simp) (by simp)
  cases hc with
  | cancelRequest _ _ valid => exact hn valid

/-- The step `prepare` takes when a server rejects a request row, with its
successor named: `rejected`. -/
theorem cancel_request_some (h : Rel c s a) (closed : a.closed = false) (server : c.role = .server) (w : U64)
    (err : fictionet_engine_http3.Error) (hrej : error err = .requestRejected)
    {v : fictionet_engine_http3.Row} (hs : a.streams w.val = some (row v)) (hr : kind v.kind = .request)
    (ready : Http3Engine.InputReady c a (.cancelRequest w.val (error err))) :
    ∃ t ch, Http3.prepare_live s (.CancelRequest w err) = ok (some (t, ch)) ∧
      Http3Engine.Step c a (.cancelRequest w.val (error err))
        (rejected a w.val v (s.config.decoder_required && !v.decoding_abandoned)) ∧
      ChargeOf ch (rejected a w.val v (s.config.decoder_required && !v.decoding_abandoned)) ∧
      (Within ch (capacity s.config) → ∃ s', Http3.commit s t = ok s' ∧ s'.config = s.config ∧
        Rel c s' (rejected a w.val v (s.config.decoder_required && !v.decoding_abandoned))) := by
  have hb : (error err == .requestRejected) = true := by rw [hrej]; rfl
  simp only [Http3.prepare_live, Http3.prepare_cancel_request, is_server_spec h.toCore, bind_ok,
    is_rejected_spec, server, decide_true, ↓reduceIte, hb]
  obtain ⟨rs, o, hrs, hids, hnd, hst, ho, hm⟩ := find_row h.toCore w
  rw [ho, bind_ok]
  cases o with
  | none => rw [hm.1] at hs; cases hs
  | some k =>
    obtain ⟨hk, hw, hs'⟩ := hm
    have hv : rs[k.val].2 = v := row_inj (Option.some.inj (hs'.symm.trans hs))
    have hr' : kind rs[k.val].2.kind = .request := by rw [hv]; exact hr
    simp only [Http3Rows.get_spec _ s.rows rs hrs k hk, bind_ok, is_request_spec, hr', decide_true, ↓reduceIte]
    simp only [hv]
    set ab := s.config.decoder_required && !v.decoding_abandoned with hab
    have heq := cancel_request_eq server hs hr
    rw [← h.config.decoder] at heq
    have valid : ∃ r, a.streams w.val = some r ∧ Http3Engine.CanCancelRequest c r (error err) := by
      refine ⟨_, hs, ?_⟩
      simp [Http3Engine.CanCancelRequest, server, row, hrej, hr]
    have cstep := Http3Engine.CoreStep.cancelRequest (c := c) a w.val (error err) valid
    have heq' : Http3Engine.cancelStream c a w.val (error err) (error err == .requestRejected) =
        rejected a w.val v ab := by
      rw [hrej]; simpa using heq
    rw [heq'] at cstep
    obtain ⟨_, hm, hu⟩ := bounded_lt h
    obtain ⟨i2, hi2, hi2v⟩ := u64_add (if v.sending_open then 1#u64 else 0#u64)
      (if v.receiving_open then 1#u64 else 0#u64) (by cases v.sending_open <;> cases v.receiving_open <;> simp)
    obtain ⟨m, hm1, hmv⟩ := u64_add i2 (if ab then 1#u64 else 0#u64)
      (by rw [hi2v]; cases v.sending_open <;> cases v.receiving_open <;> cases ab <;> simp)
    obtain ⟨i4, hi4, hi4v⟩ := u64_add s.charge.mandatory m
      (by rw [hmv, hi2v]; cases v.sending_open <;> cases v.receiving_open <;> cases ab <;> simp <;> omega)
    obtain ⟨i6, hi6, hi6v⟩ := u64_add s.charge.upper (if !v.cancellation_notified then 1#u64 else 0#u64)
      (by cases v.cancellation_notified <;> simp <;> omega)
    have e1 : (s.config.decoder_required && decide ¬v.decoding_abandoned = true) = ab := by
      rw [hab]; cases v.decoding_abandoned <;> simp
    have e2 : (decide ¬v.cancellation_notified = true) = !v.cancellation_notified := by
      cases v.cancellation_notified <;> simp
    have hM : i4.val = s.charge.mandatory.val + (if v.sending_open then 1 else 0) +
        (if v.receiving_open then 1 else 0) + (if ab then 1 else 0) := by
      rw [hi4v, hmv, hi2v]
      cases v.sending_open <;> cases v.receiving_open <;> cases ab <;> simp
    have hU : i6.val = s.charge.upper.val + (if v.cancellation_notified then 0 else 1) := by
      rw [hi6v]; cases v.cancellation_notified <;> simp
    have hui := (items_lt h).2
    obtain ⟨y, hy, hyv⟩ := u64_add s.charge.upper_items (if !v.cancellation_notified then 1#u64 else 0#u64)
      (by cases v.cancellation_notified <;> simp <;> omega)
    have hUI : y.val = s.charge.upper_items.val + (if v.cancellation_notified then 0 else 1) := by
      rw [hyv]; cases v.cancellation_notified <;> simp
    have chg := rejected_charge h.toCore (w := w.val) (v := v) (abandon := ab)
      { s.charge with mandatory := i4, upper := i6, upper_items := y } ⟨rfl, rfl⟩ hM ⟨hU, hUI⟩
    refine ⟨.Reject k w (rejectRow v ab) ⟨v.sending_open, v.receiving_open, ab, !v.cancellation_notified⟩,
      { s.charge with mandatory := i4, upper := i6, upper_items := y }, ?_,
      step_core h.toCore closed ready cstep (Or.inl (by rw [(rejected_parts _ _ _ _).2.2.2.2]; exact closed)),
      chg, fun wi => ?_⟩
    · simp only [one_if_spec, bind_ok, e1, e2, hi2, hm1, hi4, hi6, hy]
      simp [rejectRow]
    · have b := (within_iff chg).mp wi
      obtain ⟨s', hs'', hc', hr''⟩ := reject_commit h.toCore rs hrs hnd hids hst k hk hr' ab
        (by rw [hw, hv]; exact b)
      rw [hw, hv] at hs'' hr''
      exact ⟨s', by simp only [Http3.commit]; exact hs'', hc', ⟨hr'', by rw [hc']; exact b⟩⟩

theorem live_cancel_request (h : Rel c s a) (closed : a.closed = false) (w : U64)
    (err : fictionet_engine_http3.Error)
    (ready : Http3Engine.InputReady c a (.cancelRequest w.val (error err))) :
    ∃ o, Http3.prepare_live s (.CancelRequest w err) = ok o ∧
      Prepared c s a (.cancelRequest w.val (error err)) o := by
  by_cases taken : c.role = .server ∧ error err = .requestRejected ∧
      ∃ v, a.streams w.val = some (row v) ∧ kind v.kind = .request
  · obtain ⟨server, hrej, v, hs, hr⟩ := taken
    obtain ⟨t, ch, hp, st, chg, cm⟩ := cancel_request_some h closed server w err hrej hs hr ready
    exact ⟨_, hp, _, st, chg, cm⟩
  simp only [Http3.prepare_live, Http3.prepare_cancel_request, is_server_spec h.toCore, bind_ok,
    is_rejected_spec]
  by_cases server : c.role = .server
  case neg =>
    simp only [server, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨none, rfl, cancel_request_none ?_⟩
    rintro ⟨r, hs, hk, _⟩
    exact server (h.clientRequests _ _ hs hk)
  simp only [server, decide_true, ↓reduceIte]
  cases hb : (error err == .requestRejected)
  case false =>
    have hrej : error err ≠ .requestRejected := by simpa using hb
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨none, rfl, cancel_request_none ?_⟩
    rintro ⟨r, hs, hk, hc⟩
    obtain ⟨rs, _, _, _, hst⟩ := h.rowsHeld
    rw [hst] at hs
    unfold lookup at hs
    cases hf : rs.find? (fun p => p.1.val == w.val) with
    | none => rw [hf] at hs; cases hs
    | some p =>
      rw [hf] at hs
      simp only [Option.map_some, Option.some.injEq] at hs
      subst hs
      simp [Http3Engine.CanCancelRequest, server, row] at hc
      exact hrej hc
  have hrej : error err = .requestRejected := by simpa using hb
  simp only [↓reduceIte]
  obtain ⟨rs, o, hrs, hids, hnd, hst, ho, hm⟩ := find_row h.toCore w
  rw [ho, bind_ok]
  cases o with
  | none =>
    refine ⟨none, rfl, cancel_request_none ?_⟩
    rintro ⟨r, hs, _⟩
    rw [hm.1] at hs; cases hs
  | some k =>
    obtain ⟨hk, hw, hs⟩ := hm
    simp only [Http3Rows.get_spec _ s.rows rs hrs k hk, bind_ok, is_request_spec]
    by_cases hr : kind rs[k.val].2.kind = .request
    case neg =>
      simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨none, rfl, cancel_request_none ?_⟩
      rintro ⟨r, hs', hk', _⟩
      rw [hs] at hs'; cases hs'
      exact hr (by simpa [row] using hk')
    simp only [hr, decide_true, ↓reduceIte]
    exact absurd ⟨server, hrej, _, hs, hr⟩ taken

#print axioms live_cancel_request

end Http3EngineRefines
