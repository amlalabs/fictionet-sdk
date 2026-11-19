import Http3EngineRefines.StopReading
import Http3EngineRefines.Sections
import Http3EngineSpec.TooLargeSizes

/-! # An oversized request

Both sides of `prepare_live` for `sectionTooLarge` (`CoreStep.sectionTooLarge`,
RFC 9114 sections 4.2.2 and 10.5.1): the section begun on a request row
needs more of the field section limit than this endpoint advertised. A
section is begun only on a server's request row that still receives and has
sent nothing (`Core.pendingRows`, `Core.clientRequests`,
`Core.requestsOpen`), so the spec's refusal is the 431 response
(`oversizedHeaders`): the row ends both halves, the 431 HEADERS, FIN and
STOP_SENDING with H3_NO_ERROR go out, and the decoder owes a Stream
Cancellation when the table is in use (RFC 9204 section 4.4.2). Below the
limit, below one line's 32, on no row, a row that does not receive, or a row
whose section has not read its whole prefix, there is no spec step and
`prepare` refuses. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-- The row after the 431 response: both halves end, the whole response is
sent. -/
def largeRow (v : fictionet_engine_http3.Row) (abandon : Bool) : fictionet_engine_http3.Row :=
  { v with
    receiving_open := false, sending_open := false, decoding_abandoned := v.decoding_abandoned || abandon,
    pending := .Empty, sending := .Finished }

/-- The 431 response, FIN and STOP_SENDING. -/
def largeOut (w : Nat) : List Http3Engine.Lower :=
  [.frame w (.headers (Http3Engine.literalSection (Http3Engine.statusFields 431))), .finish w,
    .stop w .noError]

/-- The spec state after the refusal of request row `w`, before its
commands. -/
def largeMid (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row) (abandon : Bool) :
    Http3Engine.Connection :=
  let a1 := Http3Engine.putStream a w (row (largeRow v abandon))
  if abandon then oweFeedback a1 w else a1

/-- The spec state after the refusal of request row `w`. -/
def refusedLarge (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row) (abandon : Bool) :
    Http3Engine.Connection :=
  Http3Engine.emit (largeMid a w v abandon) (largeOut w) []

theorem largeMid_lower (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon : Bool) : (largeMid a w v abandon).lower = a.lower := by
  unfold largeMid oweFeedback; cases abandon <;> simp [Http3Engine.putStream]

theorem largeMid_upper (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon : Bool) : (largeMid a w v abandon).upper = a.upper := by
  unfold largeMid oweFeedback; cases abandon <;> simp [Http3Engine.putStream]

theorem largeMid_deferred (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon : Bool) : Output.deferred (largeMid a w v abandon) =
      Output.deferred a + (if abandon then 1 else 0) := by
  unfold largeMid
  cases abandon <;> simp only [Bool.false_eq_true, ↓reduceIte, deferred_owe, deferred_putStream, Nat.add_zero]

theorem largeMid_outstanding (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon : Bool) : (largeMid a w v abandon).qpack.outstanding = a.qpack.outstanding := by
  unfold largeMid oweFeedback; cases abandon <;> simp [Http3Engine.putStream]

theorem refusedLarge_closed (a : Http3Engine.Connection) (w : Nat) (v : fictionet_engine_http3.Row)
    (abandon : Bool) : (refusedLarge a w v abandon).closed = a.closed := by
  unfold refusedLarge largeMid oweFeedback; cases abandon <;> simp [Http3Engine.emit, Http3Engine.putStream]

/-- The 431 response's charge (`status_cost`). -/
theorem status_lower (w : Nat) :
    Output.lower (.frame w (.headers (Http3Engine.literalSection (Http3Engine.statusFields 431)))) = 14 := by
  simp [Output.lower, Output.frame, Output.sectionStorage, Output.representation,
    Http3Engine.literalSection, Http3Engine.statusFields, Http3Engine.ascii]
  decide +kernel

theorem largeOut_eq (w : Nat) : largeOut w =
    (([] ++ [.frame w (.headers (Http3Engine.literalSection (Http3Engine.statusFields 431)))]) ++
      [.finish w]) ++ [.stop w .noError] := rfl

theorem largeOut_charges (w : Nat) :
    Output.applicationCharge (largeOut w) = 15 ∧ Output.mandatoryCharge (largeOut w) = 1 ∧
      Output.applicationItems (largeOut w) = 2 := by
  have hs := status_lower w
  rw [largeOut_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [app_snoc, app_snoc, app_snoc]
    simp only [Output.Mandatory, Bool.false_eq_true, ↓reduceIte, hs]
    rfl
  · rw [man_snoc, man_snoc, man_snoc]
    simp only [Output.Mandatory, Bool.false_eq_true, ↓reduceIte]
    rfl
  · rw [items_snoc, items_snoc, items_snoc]
    simp only [Output.Mandatory, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem status_mand (c : Http3Engine.Config) (w : U64) :
    Output.Mandatory (lower c (.Status w .FieldsTooLarge)) = false := rfl
theorem status_low (c : Http3Engine.Config) (w : U64) :
    Output.lower (lower c (.Status w .FieldsTooLarge)) = 14 := status_cost c w
theorem finish_mand (c : Http3Engine.Config) (w : U64) : Output.Mandatory (lower c (.Finish w)) = false := rfl
theorem finish_low (c : Http3Engine.Config) (w : U64) : Output.lower (lower c (.Finish w)) = 1 := rfl
theorem stop_mand (c : Http3Engine.Config) (w : U64) : Output.Mandatory (lower c (.Stop w .NoError)) = true := rfl
theorem stop_low (c : Http3Engine.Config) (w : U64) : Output.lower (lower c (.Stop w .NoError)) = 1 := rfl

/-- `sectionTooLarge` on a server's request row that still receives and has
taken and sent nothing: `refusedLarge`. -/
theorem too_large_eq (server : c.role = .server) {w : Nat} {v : fictionet_engine_http3.Row}
    (hs : a.streams w = some (row v)) (hk : kind v.kind = .request) (ho : v.receiving_open = true)
    (hra : v.receiving_abandoned = false) (hse : v.sending = .Initial) :
    Http3Engine.receiveSectionTooLarge c a w =
      refusedLarge a w v (decide (Http3Engine.DecoderRequired c) && !v.decoding_abandoned) := by
  classical
  have hkr : (row v).kind = .request := by simpa [row] using hk
  unfold Http3Engine.receiveSectionTooLarge Http3Engine.oversizedHeaders refusedLarge largeMid largeRow
    largeOut Http3Engine.abandon oweFeedback
  cases hda : v.decoding_abandoned <;>
    by_cases ht : (Http3Engine.settingsValues c.localSettings).table = 0 <;>
    simp [hs, hkr, row, ho, server, hda, ht, hra, hse, sendingOf, Http3Engine.putStream, Http3Engine.emit,
      floor_nil, Http3Engine.DecoderRequired] <;>
    (try split_ifs) <;> simp_all

/-- The charge of `refusedLarge`: the 431 response and FIN in the
application budget, the STOP_SENDING and an owed Stream Cancellation in the
mandatory one; nothing is notified. -/
theorem large_charge (h : Core c s a) {w : Nat} {v : fictionet_engine_http3.Row} {abandon : Bool}
    (ch : fictionet_engine_http3.Charge)
    (hA : ch.application.val = s.charge.application.val + 15 ∧
      ch.application_items.val = s.charge.application_items.val + 2)
    (hM : ch.mandatory.val = s.charge.mandatory.val + (1 + if abandon then 1 else 0))
    (hU : ch.upper = s.charge.upper ∧ ch.upper_items = s.charge.upper_items) :
    ChargeOf ch (refusedLarge a w v abandon) := by
  have hq := h.unfilled.qpack
  obtain ⟨oA, oM, oI⟩ := largeOut_charges w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [refusedLarge, Http3Engine.emit, largeMid_lower]
    rw [Output.applicationCharge_append, oA, hA.1, h.application]
  · simp only [refusedLarge, deferred_emit, largeMid_deferred]
    simp only [Http3Engine.emit, largeMid_lower]
    rw [Output.mandatoryCharge_append, oM, hM, h.mandatory]
    omega
  · simp only [refusedLarge, Http3Engine.emit, List.append_nil, largeMid_upper, hU, h.upperCharge]
  · simp only [refusedLarge, Http3Engine.emit, largeMid_outstanding]
    rw [hq]; simp [Http3Engine.outstandingStorage]
  · simp only [refusedLarge, Http3Engine.emit, largeMid_lower]
    rw [Output.applicationItems_append, oI, hA.2, h.applicationItems]
  · simp only [refusedLarge, Http3Engine.emit, List.append_nil, largeMid_upper, hU, h.upperItems]

/-- `commit` of `TooLarge`: the row, the owed Stream Cancellation when due,
then the 431 response, FIN and STOP_SENDING. -/
theorem too_large_commit (h : Core c s a) (rs : Entries) (hrs : Http3Rows.Holds s.rows rs)
    (hnd : (rs.map (·.1.val)).Nodup) (hids : a.streamIds = rs.map (·.1.val))
    (hst : ∀ id, a.streams id = lookup rs id) (k : Usize) (hk : k.val < rs.length)
    (hreq : kind rs[k.val].2.kind = .request) (abandon : Bool)
    (fit : Output.Bounded (capacity s.config) (refusedLarge a rs[k.val].1.val rs[k.val].2 abandon)) :
    ∃ s', Http3.too_large s k rs[k.val].1 (largeRow rs[k.val].2 abandon) abandon = ok s' ∧
      s'.config = s.config ∧ Core c s' (refusedLarge a rs[k.val].1.val rs[k.val].2 abandon) := by
  set v := rs[k.val].2 with hv
  set w := rs[k.val].1 with hw
  have hold : a.streams w.val = some (row v) := by rw [hst]; exact lookup_at rs hnd k.val hk
  obtain ⟨_, hloc, _⟩ := h.requestsOpen _ _ hold (by simpa [row] using hreq)
  obtain ⟨r', hr', h1⟩ := set_core h rs hrs hnd hids hst k hk (largeRow v abandon)
    (by simp [largeRow, hv]) (fun _ e => by simp [largeRow] at e)
    (fun hl => by rw [← hw] at hl; rw [hloc] at hl; cases hl) (fun hp => by simp [largeRow] at hp)
    (by simp [largeRow, PendingValid])
  obtain ⟨fA, fM, _, _, fAI, _⟩ := fit
  simp only [refusedLarge, deferred_emit, largeMid_deferred] at fM
  simp only [refusedLarge, Http3Engine.emit, largeMid_lower] at fA fM fAI
  have hs := status_lower w.val
  have pA : ∀ l : List Http3Engine.Lower, Output.applicationCharge (a.lower ++ l) =
      Output.applicationCharge a.lower + Output.applicationCharge l := fun l => Output.applicationCharge_append _ _
  have pM : ∀ l : List Http3Engine.Lower, Output.mandatoryCharge (a.lower ++ l) =
      Output.mandatoryCharge a.lower + Output.mandatoryCharge l := fun l => Output.mandatoryCharge_append _ _
  have pI : ∀ l : List Http3Engine.Lower, Output.applicationItems (a.lower ++ l) =
      Output.applicationItems a.lower + Output.applicationItems l := fun l => Output.applicationItems_append _ _
  rw [pA] at fA; rw [pM] at fM; rw [pI] at fAI
  obtain ⟨oA, oM, oI⟩ := largeOut_charges w.val
  rw [oA] at fA; rw [oM] at fM; rw [oI] at fAI
  have step2 : ∃ s2, (if abandon then Http3.owe_cancellation { s with rows := r' } w
        else ok { s with rows := r' }) = ok s2 ∧ s2.config = s.config ∧
      Core c s2 (largeMid a w.val v abandon) := by
    unfold largeMid
    cases abandon
    · exact ⟨_, rfl, rfl, by simpa using h1⟩
    · simp only [↓reduceIte] at fM
      obtain ⟨s2, hs2, hc2, h2⟩ := owe_core h1 w (by
        rw [deferred_putStream]
        simp only [Http3Engine.putStream]
        omega)
      exact ⟨s2, hs2, hc2, by simpa using h2⟩
  obtain ⟨s2, hs2, hc2, h2⟩ := step2
  have l2 := largeMid_lower a w.val v abandon
  have d2 := largeMid_deferred a w.val v abandon
  obtain ⟨s3, hs3, hc3, h3⟩ := command_core h2 (.Status w .FieldsTooLarge)
    ⟨by
      rw [hc2, l2, app_snoc, status_mand, status_low]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega,
     by
      rw [hc2, l2, d2, man_snoc, status_mand]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega,
     by
      rw [hc2, l2, items_snoc, status_mand]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega⟩
    (fun _ => rfl)
  have l3 : (Http3Engine.emit (largeMid a w.val v abandon)
      [lower c (.Status w .FieldsTooLarge)] []).lower = a.lower ++ [lower c (.Status w .FieldsTooLarge)] := by
    simp [Http3Engine.emit, l2]
  obtain ⟨s4, hs4, hc4, h4⟩ := command_core h3 (.Finish w)
    ⟨by
      rw [hc3, hc2, l3, app_snoc, app_snoc, status_mand, status_low, finish_mand, finish_low]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega,
     by
      rw [hc3, hc2, l3, deferred_emit, d2, man_snoc, man_snoc, status_mand, finish_mand]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega,
     by
      rw [hc3, hc2, l3, items_snoc, items_snoc, status_mand, finish_mand]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega⟩
    (fun _ => rfl)
  have l4 : (Http3Engine.emit (Http3Engine.emit (largeMid a w.val v abandon)
      [lower c (.Status w .FieldsTooLarge)] []) [lower c (.Finish w)] []).lower =
      a.lower ++ [lower c (.Status w .FieldsTooLarge), lower c (.Finish w)] := by
    simp [Http3Engine.emit, l2]
  obtain ⟨s5, hs5, hc5, h5⟩ := command_core h4 (.Stop w .NoError)
    ⟨by
      rw [hc4, hc3, hc2, l4, app_snoc, show a.lower ++ [lower c (.Status w .FieldsTooLarge), lower c (.Finish w)] =
        (a.lower ++ [lower c (.Status w .FieldsTooLarge)]) ++ [lower c (.Finish w)] by simp,
        app_snoc, app_snoc, status_mand, status_low, finish_mand, finish_low, stop_mand]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega,
     by
      rw [hc4, hc3, hc2, l4, deferred_emit, deferred_emit, d2, man_snoc,
        show a.lower ++ [lower c (.Status w .FieldsTooLarge), lower c (.Finish w)] =
          (a.lower ++ [lower c (.Status w .FieldsTooLarge)]) ++ [lower c (.Finish w)] by simp,
        man_snoc, man_snoc, status_mand, finish_mand, stop_mand, stop_low]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega,
     by
      rw [hc4, hc3, hc2, l4, items_snoc, show a.lower ++ [lower c (.Status w .FieldsTooLarge), lower c (.Finish w)] =
        (a.lower ++ [lower c (.Status w .FieldsTooLarge)]) ++ [lower c (.Finish w)] by simp,
        items_snoc, items_snoc, status_mand, finish_mand, stop_mand]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega⟩
    (fun _ => rfl)
  refine ⟨s5, ?_, by rw [hc5, hc4, hc3, hc2], ?_⟩
  · unfold Http3.too_large
    rw [hr', bind_ok, hs2, bind_ok, hs3, bind_ok, hs4, bind_ok]
    exact hs5
  · have e : Http3Engine.emit (Http3Engine.emit (Http3Engine.emit (largeMid a w.val v abandon)
        [lower c (.Status w .FieldsTooLarge)] []) [lower c (.Finish w)] []) [lower c (.Stop w .NoError)] [] =
        refusedLarge a w.val v abandon := by
      simp [refusedLarge, largeOut, Http3Engine.emit, lower, statusCode, error, floor_nil]
    rw [← e]; exact h5

/-- No `sectionTooLarge` step for this input. -/
theorem too_large_none {w m : Nat} (hn : ∀ a', ¬ Http3Engine.CoreStep c a (.sectionTooLarge w m) a') :
    Prepared c s a (.sectionTooLarge w m) none :=
  none_of hn (by simp) (by simp)

theorem live_section_too_large (h : Rel c s a) (closed : a.closed = false) (w m : U64)
    (ready : Http3Engine.InputReady c a (.sectionTooLarge w.val m.val)) :
    ∃ o, Http3.prepare_live s (.SectionTooLarge w m) = ok o ∧
      Prepared c s a (.sectionTooLarge w.val m.val) o ∧
      ∀ q, o = some q → PreparedTo c s a (.sectionTooLarge w.val m.val) q
        (Http3Engine.receiveSectionTooLarge c a w.val) := by
  classical
  have hiff := fun a' => sectionTooLarge_iff (c := c) (s := a) (s' := a') (id := w.val) m.hBounds
  have no : (∀ a', ¬ Http3Engine.CoreStep c a (.sectionTooLarge w.val m.val) a') →
      ∃ o, (ok none : Result (Option (fictionet_engine_http3.Transition × fictionet_engine_http3.Charge))) = ok o ∧
        Prepared c s a (.sectionTooLarge w.val m.val) o ∧
        ∀ q, o = some q → PreparedTo c s a (.sectionTooLarge w.val m.val) q
          (Http3Engine.receiveSectionTooLarge c a w.val) :=
    fun hn => ⟨none, rfl, too_large_none hn, fun _ e => by cases e⟩
  simp only [Http3.prepare_live, Http3.prepare_section_too_large]
  have hfm := h.config.fieldMax
  by_cases small : m.val ≤ c.fieldMax ∨ m.val < 32
  · have hb : (decide (m ≤ s.config.field_max) || decide (m < fictionet_engine_http3.LINE_MINIMUM)) = true := by
      simp [fictionet_engine_http3.LINE_MINIMUM, ← hfm]
      rcases small with x | x
      · left; scalar_tac
      · right; scalar_tac
    simp only [hb, ↓reduceIte]
    apply no; intro a' hc
    obtain ⟨_, ⟨over, _⟩, low⟩ := (hiff a').mp hc
    omega
  have hb : (decide (m ≤ s.config.field_max) || decide (m < fictionet_engine_http3.LINE_MINIMUM)) = false := by
    simp [fictionet_engine_http3.LINE_MINIMUM, ← hfm]
    constructor <;> scalar_tac
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨rs, o, hrs, hids, hnd, hst, ho, hm⟩ := find_row h.toCore w
  rw [ho, bind_ok]
  cases o with
  | none =>
    apply no; intro a' hc
    obtain ⟨_, ⟨_, r, _, hr, _⟩, _⟩ := (hiff a').mp hc
    rw [hm.1] at hr; cases hr
  | some k =>
  obtain ⟨hk, hw, hs⟩ := hm
  simp only [Http3Rows.get_spec _ s.rows rs hrs k hk, bind_ok]
  cases hro : rs[k.val].2.receiving_open with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply no; intro a' hc
    obtain ⟨_, ⟨_, r, _, hr, ho', _⟩, _⟩ := (hiff a').mp hc
    rw [hs] at hr; cases hr
    simp [row, hro] at ho'
  | true =>
  simp only [↓reduceIte]
  cases hp : rs[k.val].2.pending with
  | Empty =>
    simp only
    apply no; intro a' hc
    obtain ⟨_, ⟨_, r, _, hr, _, hpend⟩, _⟩ := (hiff a').mp hc
    rw [hs] at hr; cases hr
    simp [row, hp, pendingOf] at hpend
  | Required _ =>
    simp only
    apply no; intro a' hc
    obtain ⟨_, ⟨_, r, _, hr, _, hpend⟩, _⟩ := (hiff a').mp hc
    rw [hs] at hr; cases hr
    simp [row, hp, pendingOf] at hpend
  | Started head =>
  simp only
  set v := rs[k.val].2 with hv
  have hold : a.streams w.val = some (row v) := hs
  obtain ⟨hreq, _⟩ := held_pending h.toCore hnd hst k.val hk (by simp [← hv, hp])
  obtain ⟨server, hra, hse⟩ := request_row_facts h.toCore hold hreq hro
  set ab := s.config.decoder_required && !v.decoding_abandoned with hab
  have heq := too_large_eq server hold hreq hro hra hse
  rw [← h.config.decoder] at heq
  have rdy : Http3Engine.SectionTooLargeReady c a w.val m.val :=
    ⟨by omega, row v, startedSection head, hold, by simp [row, hro], by simp [row, hp, pendingOf]⟩
  have cstep := (hiff _).mpr ⟨rfl, rdy, by omega⟩
  rw [heq] at cstep
  obtain ⟨ha', hm', _⟩ := bounded_lt h
  have hlt := h.bounded
  obtain ⟨i, hi, hiv⟩ := u64_add fictionet_engine_http3.STATUS_CHARGE 1#u64 (by
    simp [fictionet_engine_http3.STATUS_CHARGE])
  have hiv' : i.val = 15 := by rw [hiv]; simp [fictionet_engine_http3.STATUS_CHARGE]
  obtain ⟨i1, hi1, hi1v⟩ := u64_add s.charge.application i (by rw [hiv']; omega)
  have hitems : s.charge.application_items.val < 2 ^ 62 := by
    have := h.applicationItems
    have := hlt.2.2.2.2.1
    have := h.fits.lowerItems
    simp only [capacity] at *
    omega
  obtain ⟨i2, hi2, hi2v⟩ := u64_add s.charge.application_items 2#u64 (by simp; omega)
  obtain ⟨i4, hi4, hi4v⟩ := u64_add 1#u64 (if ab then 1#u64 else 0#u64) (by cases ab <;> simp)
  obtain ⟨i5, hi5, hi5v⟩ := u64_add s.charge.mandatory i4 (by rw [hi4v]; cases ab <;> simp <;> omega)
  have e1 : (s.config.decoder_required && decide ¬v.decoding_abandoned = true) = ab := by
    rw [hab]; cases v.decoding_abandoned <;> simp
  have chg := large_charge (c := c) (a := a) (w := w.val) (v := v) (abandon := ab) h.toCore
    { s.charge with application := i1, application_items := i2, mandatory := i5 }
    ⟨by show i1.val = _; rw [hi1v, hiv'], by show i2.val = _; rw [hi2v]; simp⟩
    (by show i5.val = _; rw [hi5v, hi4v]; cases ab <;> simp) ⟨rfl, rfl⟩
  have pt : PreparedTo c s a (.sectionTooLarge w.val m.val) (.TooLarge k w (largeRow v ab) ab,
      { s.charge with application := i1, application_items := i2, mandatory := i5 })
      (Http3Engine.receiveSectionTooLarge c a w.val) := by
    rw [heq]
    refine ⟨step_core h.toCore closed ready cstep (Or.inl (by rw [refusedLarge_closed]; exact closed)), chg,
      fun wi => ?_⟩
    have b := (within_iff chg).mp wi
    have hr' : kind rs[k.val].2.kind = .request := hreq
    obtain ⟨s', hs'', hc', hr''⟩ := too_large_commit h.toCore rs hrs hnd hids hst k hk hr' ab
      (by rw [hw]; exact b)
    rw [hw] at hs'' hr''
    exact ⟨s', by simp only [Http3.commit]; exact hs'', hc', ⟨hr'', by rw [hc']; exact b⟩⟩
  refine ⟨some (.TooLarge k w (largeRow v ab) ab,
      { s.charge with application := i1, application_items := i2, mandatory := i5 }), ?_,
    pt.prepared, fun q hq => by cases hq; exact pt⟩
  simp only [hi, hi1, hi2, one_if_spec, bind_ok, e1, hi4, hi5]
  simp [largeRow, hw]

#print axioms live_section_too_large

/-- A section whose size passes 64 bits reaches the engine as `u64::MAX`:
`SectionTooLarge w u64::MAX`. From a related state, for lines the reader has
read, the spec's core steps at the real size and at `u64::MAX` are the same
both ways (`Interface.sectionTooLarge_saturate_iff`, under the engine's
field limit bound `Small.fieldMax`), and their successor is
`receiveSectionTooLarge` either way, so `live_section_too_large` at
`u64::MAX` decides the real size too. The step 5 reader saturates the sum to
`u64::MAX`. -/
theorem too_large_saturated (h : Core c s a) (id : Nat) {limits : Qpack.Limits} {bytes : Http3Engine.Bytes}
    {lines : List Qpack.Rep} (lengthBound : Http3Engine.VarInt bytes.length)
    (parsed : Qpack.Interface.readReps limits bytes = .ok lines)
    (big : 2 ^ 64 ≤ (lines.map Http3Engine.representationMinimum).sum) (a' : Http3Engine.Connection) :
    (Http3Engine.CoreStep c a (.sectionTooLarge id (lines.map Http3Engine.representationMinimum).sum) a' ↔
      Http3Engine.CoreStep c a (.sectionTooLarge id (U64.max : Nat)) a') ∧
    (Http3Engine.CoreStep c a (.sectionTooLarge id (U64.max : Nat)) a' →
      a' = Http3Engine.receiveSectionTooLarge c a id) := by
  have small : c.fieldMax < 2 ^ 62 := by rw [h.config.fieldMax]; exact h.small.fieldMax
  have hm : (U64.max : Nat) = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  rw [hm]
  exact ⟨sectionTooLarge_saturate_iff lengthBound parsed big small,
    fun st => ((sectionTooLarge_iff (by omega)).mp st).1⟩

#print axioms too_large_saturated

end Http3EngineRefines
