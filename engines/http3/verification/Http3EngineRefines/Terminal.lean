import Http3EngineRefines.RequestEnd

/-! # The end of a peer stream's halves, unknown stream octets and reader faults

Both sides of `prepare_live` for `finish` (`receiveFinish`), `reset`
(`receiveReset`), `stop` (`receiveStop`), `unknownData` (`receiveUnknown`) and
`malformed` (`faultResult`, every fault escalated to the connection).
A critical stream's end is H3_CLOSED_CRITICAL_STREAM (RFC 9114 section
6.2.1); a stream whose type has not arrived, a push prefix or an unknown
type stops receiving (sections 6.2 and 9); octets of an unknown type count
toward H3_EXCESSIVE_LOAD (section 10.5). A request row's STOP_SENDING ends its sending half with a RESET_STREAM
carrying the meaning of the peer's code (sections 4.1.1 and 8); its FIN
before HEADERS cancels the request with H3_REQUEST_INCOMPLETE, and its
RESET_STREAM abandons the request (sections 4.1 and 4.1.2, `RequestEnd`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-- The row at position `k` stops receiving. -/
theorem stop_receiving_core (h : Core c s a) (rs : Entries) (hrs : Http3Rows.Holds s.rows rs)
    (hnd : (rs.map (·.1.val)).Nodup) (hids : a.streamIds = rs.map (·.1.val))
    (hst : ∀ id, a.streams id = lookup rs id) (k : Usize) (hk : k.val < rs.length)
    (hq : kind rs[k.val].2.kind ≠ .request) :
    ∃ s', Http3.stop_receiving s k = ok s' ∧ s'.config = s.config ∧ s'.charge = s.charge ∧
      Core c s' (Http3Engine.putStream a rs[k.val].1.val { row rs[k.val].2 with receivingOpen := false }) := by
  obtain ⟨r', hr', hc⟩ := set_core h rs hrs hnd hids hst k hk { rs[k.val].2 with receiving_open := false }
    rfl (fun hk' => absurd hk' hq)
    (fun hl => by
      have := h.localCritical _ _ (by rw [hst]; exact lookup_at rs hnd k.val hk) hl
      simpa [row] using this)
    (fun hp => absurd (held_empty h hnd hst k.val hk hq) hp)
    (by simpa using held_valid h hnd hst k.val hk)
  refine ⟨{ s with rows := r' }, ?_, rfl, rfl, hc⟩
  unfold Http3.stop_receiving
  rw [Http3Rows.get_spec _ s.rows rs hrs k hk, bind_ok, hr', bind_ok]

theorem stream_none_of (hst : ∀ id, a.streams id = lookup rs id) {w : Nat} (hn : a.streams w = none) :
    lookup rs w = none := by rw [← hst]; exact hn

/-- The engine's decision on the row a terminal event names, by kind. -/
theorem kind_cases (k : fictionet_engine_http3.Kind) :
    (kind k = .control ∨ kind k = .encoder ∨ kind k = .decoder) ∨
    (kind k = .prefix ∨ kind k = .pushPrefix ∨ kind k = .ignored) ∨ kind k = .request := by
  cases k <;> simp [kind]

/-- The row whose FIN cut its field section short: it stops receiving and
forgets the section. -/
def truncRow (v : fictionet_engine_http3.Row) : fictionet_engine_http3.Row :=
  { v with receiving_open := false, pending := .Empty }

/-- `receiveFinish` of a row inside a field section: H3_FRAME_ERROR after
the row stops receiving and forgets the section (RFC 9114 section 7.1). -/
theorem finish_truncated_eq {w : Nat} {v : fictionet_engine_http3.Row}
    (hs : a.streams w = some (row v)) (ho : v.receiving_open = true) (hpe : pendingOf v.pending ≠ []) :
    Http3Engine.receiveFinish c a w =
      Http3Engine.connectionError (Http3Engine.putStream a w (row (truncRow v))) (error .Frame) := by
  have hrow : { row v with receivingOpen := false, pending := [] } = row (truncRow v) := by
    cases hra : v.receiving_abandoned <;> simp [row, truncRow, hra]
  cases hp : v.pending with
  | Empty => simp [hp, pendingOf] at hpe
  | Required r =>
    simp only [Http3Engine.receiveFinish, hs, row, ho, hp, pendingOf]
    simp only [row, hp, pendingOf] at hrow
    simp [hrow, error]
  | Started r =>
    simp only [Http3Engine.receiveFinish, hs, row, ho, hp, pendingOf]
    simp only [row, hp, pendingOf] at hrow
    simp [hrow, error]

/-- FIN inside a section, on both sides: the truncated row and the
connection error. -/
theorem truncated_prepared (h : Rel c s a) (closed : a.closed = false) (w : U64)
    (ready : Http3Engine.InputReady c a (.finish w.val))
    (rs : Entries) (hrs : Http3Rows.Holds s.rows rs) (hnd : (rs.map (·.1.val)).Nodup)
    (hids : a.streamIds = rs.map (·.1.val)) (hst : ∀ id, a.streams id = lookup rs id)
    (k : Usize) (hk : k.val < rs.length) (hw : rs[k.val].1 = w)
    (core : Http3Engine.CoreStep c a (.finish w.val)
      (Http3Engine.connectionError (Http3Engine.putStream a w.val (row (truncRow rs[k.val].2))) (error .Frame))) :
    ∃ p, Http3.truncated s k rs[k.val].2 = ok p ∧ PreparedTo c s a (.finish w.val) p
      (Http3Engine.connectionError (Http3Engine.putStream a w.val (row (truncRow rs[k.val].2))) (error .Frame)) := by
  obtain ⟨ch, hch, hA, hM, hU⟩ := plus_error_spec h
  obtain ⟨r', hr', hc1⟩ := set_core h.toCore rs hrs hnd hids hst k hk (truncRow rs[k.val].2) rfl
    (fun _ ho => by simp [truncRow] at ho)
    (fun hl => by
      have := h.localCritical _ _ (by rw [hst]; exact lookup_at rs hnd k.val hk) hl
      simpa [row, truncRow] using this)
    (fun hp => by simp [truncRow, pendingOf] at hp)
    (by simp [truncRow, PendingValid])
  rw [hw] at hc1
  have charge := error_charge hc1 .Frame ch hA hM hU
  refine ⟨(.Truncated k (truncRow rs[k.val].2), ch), by unfold Http3.truncated; rw [hch, bind_ok]; rfl,
    Or.inl ⟨closed, ready, _, _, .core _ core, Or.inl rfl, (closeNotifications_quiet c a _ ?_ ?_).symm⟩,
    charge, fun wi => ?_⟩
  · intro id r hs
    exact rows_quiet hc1 id r (by simpa [Http3Engine.connectionError, Http3Engine.emit] using hs)
  · intro id r hs
    exact hc1.clientRequests id r (by simpa [Http3Engine.connectionError, Http3Engine.emit] using hs)
  · have b := (within_iff charge).mp wi
    obtain ⟨s', hs', hcfg, hr⟩ := connection_error_core hc1 .Frame b
    exact ⟨s', by simp only [Http3.commit]; rw [hr', bind_ok]; exact hs', hcfg, ⟨hr, by rw [hcfg]; exact b⟩⟩

theorem live_finish (h : Rel c s a) (closed : a.closed = false) (w : U64)
    (ready : Http3Engine.InputReady c a (.finish w.val)) :
    ∃ o, Http3.prepare_live s (.Finish w) = ok o ∧ Prepared c s a (.finish w.val) o := by
  simp only [Http3.prepare_live, Http3.prepare_finish, receive_direction_spec h.toCore, bind_ok]
  by_cases hgo : Http3Engine.VarInt w.val ∧ Http3Engine.ProviderReceiveDirection c.role w.val
  · have hcond : (decide (w ≤ fictionet_engine_http3.VARINT_MAX) &&
        decide (Http3Engine.ProviderReceiveDirection c.role w.val)) = true := by
      simp [(varint_le w).mpr hgo.1, hgo.2]
    rw [hcond]
    simp only [↓reduceIte]
    have cstep := Http3Engine.CoreStep.finish (c := c) a w.val hgo.1 hgo.2
    obtain ⟨rs, o, hrs, hids, hnd, hst, ho, hm⟩ := find_row h.toCore w
    rw [ho, bind_ok]
    cases o with
    | none =>
      have e : Http3Engine.receiveFinish c a w.val = a := by simp [Http3Engine.receiveFinish, hm.1]
      rw [e] at cstep
      exact ⟨_, rfl, some_of h closed ready cstep (Or.inl closed) (charge_same h.toCore rfl rfl rfl rfl)
        fun _ => ⟨s, rfl, rfl, h.toCore⟩⟩
    | some k =>
      obtain ⟨hk, hw, hs⟩ := hm
      simp only [Http3Rows.get_spec _ s.rows rs hrs k hk, bind_ok]
      cases hro : rs[k.val].2.receiving_open with
      | false =>
        have e : Http3Engine.receiveFinish c a w.val = a := by
          simp [Http3Engine.receiveFinish, hs, row, hro]
        rw [e] at cstep
        exact ⟨_, rfl, some_of h closed ready cstep (Or.inl closed) (charge_same h.toCore rfl rfl rfl rfl)
          fun _ => ⟨s, rfl, rfl, h.toCore⟩⟩
      | true =>
        simp only [↓reduceIte, has_pending_spec, bind_ok]
        by_cases hpe : pendingOf rs[k.val].2.pending = []
        swap
        · -- FIN inside a field section
          simp only [hpe, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
          rw [finish_truncated_eq hs hro hpe] at cstep
          obtain ⟨p, hp, hpre⟩ := truncated_prepared h closed w ready rs hrs hnd hids hst k hk hw cstep
          exact ⟨some p, by rw [hp, bind_ok], hpre.prepared⟩
        simp only [hpe, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          critical_kind_spec, bind_ok]
        have hfin : Http3Engine.receiveFinish c a w.val =
            Http3Engine.processFinish c a w.val (row rs[k.val].2) := by
          simp [Http3Engine.receiveFinish, hs, row, hro, pending_empty hpe]
        rw [hfin] at cstep
        rcases kind_cases rs[k.val].2.kind with hc | hq | hr
        · have e : Http3Engine.processFinish c a w.val (row rs[k.val].2) =
              Http3Engine.connectionError a (error .ClosedCritical) := by
            rcases hc with hc | hc | hc <;> simp [Http3Engine.processFinish, row, hc, error]
          rw [e] at cstep
          obtain ⟨p, hp, hpre⟩ := error_prepared h closed ready .ClosedCritical cstep
          exact ⟨some p, by simp [hc, hp], hpre⟩
        · have hnc : ¬ (kind rs[k.val].2.kind = .control ∨ kind rs[k.val].2.kind = .encoder ∨
              kind rs[k.val].2.kind = .decoder) := by
            rcases hq with hq | hq | hq <;> simp [hq]
          have hnq : kind rs[k.val].2.kind ≠ .request := by rcases hq with hq | hq | hq <;> simp [hq]
          have e : Http3Engine.processFinish c a w.val (row rs[k.val].2) =
              Http3Engine.putStream a w.val { row rs[k.val].2 with receivingOpen := false } := by
            rcases hq with hq | hq | hq <;> simp [Http3Engine.processFinish, row, hq]
          rw [e] at cstep
          obtain ⟨s', hs', hc', hch, hr'⟩ := stop_receiving_core h.toCore rs hrs hnd hids hst k hk hnq
          rw [hw] at hr'
          refine ⟨some (.StopReceiving k, s.charge), by simp [hnc, quiet_kind_spec, hq], some_of h closed ready cstep (Or.inl closed)
            (charge_same h.toCore rfl rfl rfl rfl) fun _ => ⟨s', by simp only [Http3.commit]; exact hs', hc', hr'⟩⟩
        · -- a request row (only a server keeps one): FIN before HEADERS cancels it
          have hnc : ¬ (kind rs[k.val].2.kind = .control ∨ kind rs[k.val].2.kind = .encoder ∨
              kind rs[k.val].2.kind = .decoder) := by simp [hr]
          obtain ⟨server, hab⟩ := request_row_facts h.toCore hs hr hro
          have hfeq := finish_request_eq server hs hr hro hab.1 hpe s.config.idempotent_empty h.config.idempotent
          rw [← h.config.decoder] at hfeq
          rw [← hfin, hfeq] at cstep
          obtain ⟨ch, hp, hA, hM, hU⟩ := prepare_cancel_spec h k w rs[k.val].2
          refine ⟨some (.Cancel k w
              (cancelRow rs[k.val].2 (s.config.decoder_required && !rs[k.val].2.decoding_abandoned))
              rs[k.val].2.sending_open (!rs[k.val].2.cancellation_notified)
              (s.config.decoder_required && !rs[k.val].2.decoding_abandoned), ch),
            by simp [hnc, quiet_kind_spec, hr, hp],
            some_of h closed ready cstep (Or.inl (by rw [cancelled_closed]; exact closed))
              (cancelled_charge h.toCore ch hA hM hU) fun b => ?_⟩
          obtain ⟨s', hs', hc', hr'⟩ := cancel_commit h.toCore rs hrs hnd hids hst k hk hr _
            (by rw [hw]; exact b)
          rw [hw] at hs' hr'
          exact ⟨s', by simp only [Http3.commit]; exact hs', hc', hr'⟩
  · have hcond : (decide (w ≤ fictionet_engine_http3.VARINT_MAX) &&
        decide (Http3Engine.ProviderReceiveDirection c.role w.val)) = false := by
      rw [Bool.eq_false_iff]; intro hc; apply hgo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨(varint_le w).mp hc.1, hc.2⟩
    rw [hcond]
    refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp)⟩
    cases hc with
    | finish _ provider direction => exact hgo ⟨provider, direction⟩

/-- FIN inside a field section through `prepare_live`, with the successor
named: `prepare_live` returns the truncation plan, and it is the spec's
step to H3_FRAME_ERROR after the row stops receiving (RFC 9114 section
7.1). `live_finish` is the same branch with the successor left open; runs
use this one. -/
theorem finish_truncated_live (h : Rel c s a) (closed : a.closed = false) (w : U64)
    (ready : Http3Engine.InputReady c a (.finish w.val))
    (hgo : Http3Engine.VarInt w.val ∧ Http3Engine.ProviderReceiveDirection c.role w.val)
    {v : fictionet_engine_http3.Row} (hv : a.streams w.val = some (row v)) (hro : v.receiving_open = true)
    (hpe : pendingOf v.pending ≠ []) :
    ∃ p, Http3.prepare_live s (.Finish w) = ok (some p) ∧ PreparedTo c s a (.finish w.val) p
      (Http3Engine.connectionError (Http3Engine.putStream a w.val (row (truncRow v))) (error .Frame)) := by
  simp only [Http3.prepare_live, Http3.prepare_finish, receive_direction_spec h.toCore, bind_ok]
  have hcond : (decide (w ≤ fictionet_engine_http3.VARINT_MAX) &&
      decide (Http3Engine.ProviderReceiveDirection c.role w.val)) = true := by
    simp [(varint_le w).mpr hgo.1, hgo.2]
  rw [hcond]
  simp only [↓reduceIte]
  have cstep := Http3Engine.CoreStep.finish (c := c) a w.val hgo.1 hgo.2
  obtain ⟨rs, o, hrs, hids, hnd, hst, ho, hm⟩ := find_row h.toCore w
  rw [ho, bind_ok]
  cases o with
  | none => rw [hm.1] at hv; cases hv
  | some k =>
    obtain ⟨hk, hw, hs⟩ := hm
    have hvk : rs[k.val].2 = v := row_inj (Option.some.inj (hs.symm.trans hv))
    simp only [Http3Rows.get_spec _ s.rows rs hrs k hk, bind_ok, hvk, hro, ↓reduceIte, has_pending_spec]
    simp only [hpe, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    rw [finish_truncated_eq hv hro hpe] at cstep
    rw [← hvk] at cstep ⊢
    obtain ⟨p, hp, hpre⟩ := truncated_prepared h closed w ready rs hrs hnd hids hst k hk hw cstep
    exact ⟨p, by rw [hp, bind_ok], hpre⟩

theorem code_le (e : fictionet_engine_http3.Error) :
    ∃ n : U64, fictionet_engine_http3.Error.code e = ok n ∧
      ((n ≤ fictionet_engine_http3.VARINT_MAX) ↔ Http3Engine.ProviderApplicationError (error e)) := by
  obtain ⟨n, hn, hnv⟩ := error_code_spec e
  refine ⟨n, hn, ?_⟩
  rw [varint_le, hnv]; rfl

theorem live_reset (h : Rel c s a) (closed : a.closed = false) (w : U64)
    (err : fictionet_engine_http3.Error)
    (ready : Http3Engine.InputReady c a (.reset w.val (error err))) :
    ∃ o, Http3.prepare_live s (.Reset w err) = ok o ∧ Prepared c s a (.reset w.val (error err)) o := by
  obtain ⟨n, hn, hnv⟩ := code_le err
  simp only [Http3.prepare_live, Http3.prepare_reset, receive_direction_spec h.toCore, hn, bind_ok]
  by_cases hgo : Http3Engine.VarInt w.val ∧ Http3Engine.ProviderApplicationError (error err) ∧
      Http3Engine.ProviderReceiveDirection c.role w.val
  · have hcond : (decide (w ≤ fictionet_engine_http3.VARINT_MAX) && decide (n ≤ fictionet_engine_http3.VARINT_MAX) &&
        decide (Http3Engine.ProviderReceiveDirection c.role w.val)) = true := by
      simp [(varint_le w).mpr hgo.1, hnv.mpr hgo.2.1, hgo.2.2]
    rw [hcond]
    simp only [↓reduceIte]
    have cstep := Http3Engine.CoreStep.reset (c := c) a w.val (error err) hgo.1 hgo.2.1 hgo.2.2
    obtain ⟨rs, o, hrs, hids, hnd, hst, ho, hm⟩ := find_row h.toCore w
    rw [ho, bind_ok]
    cases o with
    | none =>
      have e : Http3Engine.receiveReset c a w.val (error err) = a := by simp [Http3Engine.receiveReset, hm.1]
      rw [e] at cstep
      exact ⟨_, rfl, some_of h closed ready cstep (Or.inl closed) (charge_same h.toCore rfl rfl rfl rfl)
        fun _ => ⟨s, rfl, rfl, h.toCore⟩⟩
    | some k =>
      obtain ⟨hk, hw, hs⟩ := hm
      simp only [Http3Rows.get_spec _ s.rows rs hrs k hk, bind_ok, critical_kind_spec]
      rcases kind_cases rs[k.val].2.kind with hc | hq | hr
      · have e : Http3Engine.receiveReset c a w.val (error err) =
            Http3Engine.connectionError a (error .ClosedCritical) := by
          rcases hc with hc | hc | hc <;> simp [Http3Engine.receiveReset, hs, row, hc, error]
        rw [e] at cstep
        obtain ⟨p, hp, hpre⟩ := error_prepared h closed ready .ClosedCritical cstep
        exact ⟨some p, by simp [hc, hp], hpre⟩
      · have hnc : ¬ (kind rs[k.val].2.kind = .control ∨ kind rs[k.val].2.kind = .encoder ∨
            kind rs[k.val].2.kind = .decoder) := by
          rcases hq with hq | hq | hq <;> simp [hq]
        have hnq : kind rs[k.val].2.kind ≠ .request := by rcases hq with hq | hq | hq <;> simp [hq]
        have e : Http3Engine.receiveReset c a w.val (error err) =
            Http3Engine.putStream a w.val { row rs[k.val].2 with receivingOpen := false } := by
          rcases hq with hq | hq | hq <;> simp [Http3Engine.receiveReset, hs, row, hq]
        rw [e] at cstep
        obtain ⟨s', hs', hc', hch, hr'⟩ := stop_receiving_core h.toCore rs hrs hnd hids hst k hk hnq
        rw [hw] at hr'
        exact ⟨some (.StopReceiving k, s.charge), by simp [hnc, quiet_kind_spec, hq],
          some_of h closed ready cstep (Or.inl closed) (charge_same h.toCore rfl rfl rfl rfl)
            fun _ => ⟨s', by simp only [Http3.commit]; exact hs', hc', hr'⟩⟩
      · -- a request row (only a server keeps one)
        have hnc : ¬ (kind rs[k.val].2.kind = .control ∨ kind rs[k.val].2.kind = .encoder ∨
            kind rs[k.val].2.kind = .decoder) := by simp [hr]
        cases hro : rs[k.val].2.receiving_open with
        | false =>
          have e : Http3Engine.receiveReset c a w.val (error err) = a := by
            simp [Http3Engine.receiveReset, hs, row, hr, hro]
          rw [e] at cstep
          exact ⟨some (.Nothing, s.charge), by simp [hnc, quiet_kind_spec, hr, hro],
            some_of h closed ready cstep (Or.inl closed) (charge_same h.toCore rfl rfl rfl rfl)
              fun _ => ⟨s, rfl, rfl, h.toCore⟩⟩
        | true =>
          obtain ⟨server, hab⟩ := request_row_facts h.toCore hs hr hro
          have hreq := reset_request_eq server hs hr hro hab.1 (error err)
          rw [← h.config.decoder] at hreq
          rw [hreq] at cstep
          obtain ⟨ch, hp, hA, hM, hU⟩ := prepare_abort_spec h k w rs[k.val].2
          refine ⟨some (.Abort k w
              (abortRow rs[k.val].2 (s.config.decoder_required && !rs[k.val].2.decoding_abandoned))
              (s.config.decoder_required && !rs[k.val].2.decoding_abandoned), ch),
            by simp [hnc, quiet_kind_spec, hr, hro, hp],
            some_of h closed ready cstep (Or.inl (by rw [aborted_closed]; exact closed))
              (aborted_charge h.toCore ch hA hM hU) fun b => ?_⟩
          obtain ⟨s', hs', hc', hr'⟩ := abort_commit h.toCore rs hrs hnd hids hst k hk hr _
            (by rw [hw]; exact b)
          rw [hw] at hs' hr'
          exact ⟨s', by simp only [Http3.commit]; exact hs', hc', hr'⟩
  · have hcond : (decide (w ≤ fictionet_engine_http3.VARINT_MAX) && decide (n ≤ fictionet_engine_http3.VARINT_MAX) &&
        decide (Http3Engine.ProviderReceiveDirection c.role w.val)) = false := by
      rw [Bool.eq_false_iff]; intro hc; apply hgo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨(varint_le w).mp hc.1.1, hnv.mp hc.1.2, hc.2⟩
    rw [hcond]
    refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) ?_⟩
    · cases hc with
      | reset _ _ provider wire direction => exact hgo ⟨provider, wire, direction⟩
    · intro id e' he r _ _ _ _ provider wire direction
      simp only [Http3Engine.Event.reset.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hgo ⟨provider, wire, direction⟩

/-! ## STOP_SENDING on a request row -/

theorem is_rejected_spec (e : fictionet_engine_http3.Error) :
    fictionet_engine_http3.is_rejected e = ok (error e == .requestRejected) := by
  cases e <;> rfl

/-- On a server's request stream, a known code keeps its meaning only
where the RFC uses it there; any other code means H3_NO_ERROR (RFC 9114
sections 4.1.1 and 8). -/
theorem server_meaning (m : Nat) (asked : Bool)
    (h1 : m ≠ 0x101) (h2 : m ≠ 0x102) (h7 : m ≠ 0x107) (hc : m ≠ 0x10c) (he : m ≠ 0x10e)
    (hr : m = 0x10b → asked = false) :
    (Http3Spec.codeMeanings .server (.resetStream .request) asked m (some false)).headD .noError = .noError := by
  unfold Http3Spec.codeMeanings
  cases hk : Http3Spec.knownErrorCode m with
  | none => rfl
  | some e =>
    have hcode : e.code = m := by
      have := List.find?_some hk
      simpa using this
    cases e <;> simp [Http3Spec.unexpectedCode, Http3Spec.expectedCode, Http3Spec.CodeSite.onRequest,
      Http3Spec.CodeSite.onMessage, Http3Spec.H3Error.code] at hcode ⊢
    all_goals first | omega | (subst hcode; simp_all)

/-- `peer_code` is the spec's `peerCode` for a request row before its
request fields arrive (no CONNECT method), on a server. -/
theorem peer_code_spec {c : Http3Engine.Config} (server : c.role = .server) (v : fictionet_engine_http3.Row)
    (hk : kind v.kind = .request) (err : fictionet_engine_http3.Error) (n : U64)
    (hn : n.val = (error err).code) :
    ∃ e, fictionet_engine_http3.peer_code n v.peer_asked_rejected = ok e ∧
      Http3Engine.peerCode c (row v) (error err) = error e := by
  have key : Http3Engine.peerCode c (row v) (error err) =
      if n.val = 0x200 then .decompression else Http3Engine.Error.ofHttpError
        ((Http3Spec.codeMeanings .server (.resetStream .request) v.peer_asked_rejected n.val
          (some false)).headD .noError) := by
    rw [hn]
    simp [Http3Engine.peerCode, row, hk, server, Http3Engine.values]
  rw [key]
  generalize v.peer_asked_rejected = asked
  unfold fictionet_engine_http3.peer_code
  have val_ne : ∀ {k : U64}, n ≠ k → n.val ≠ k.val := fun hne hv => hne (UScalar.eq_of_val_eq hv)
  by_cases h0 : n = 512#u64
  · have hv : n.val = 512 := by rw [h0]; rfl
    exact ⟨.Decompression, by simp [h0], by rw [hv]; rfl⟩
  have v0 := val_ne h0
  by_cases h1 : n = 257#u64
  · have hv : n.val = 257 := by rw [h1]; rfl
    refine ⟨.General, by simp [h0, h1], ?_⟩
    rw [hv]; cases asked <;> decide
  have v1 := val_ne h1
  by_cases h2 : n = 258#u64
  · have hv : n.val = 258 := by rw [h2]; rfl
    refine ⟨.Internal, by simp [h0, h1, h2], ?_⟩
    rw [hv]; cases asked <;> decide
  have v2 := val_ne h2
  by_cases h7 : n = 263#u64
  · have hv : n.val = 263 := by rw [h7]; rfl
    refine ⟨.ExcessiveLoad, by simp [h0, h1, h2, h7], ?_⟩
    rw [hv]; cases asked <;> decide
  have v7 := val_ne h7
  by_cases hc : n = 268#u64
  · have hv : n.val = 268 := by rw [hc]; rfl
    refine ⟨.RequestCancelled, by simp [h0, h1, h2, h7, hc], ?_⟩
    rw [hv]; cases asked <;> decide
  have vc := val_ne hc
  by_cases he : n = 270#u64
  · have hv : n.val = 270 := by rw [he]; rfl
    refine ⟨.Message, by simp [h0, h1, h2, h7, hc, he], ?_⟩
    rw [hv]; cases asked <;> decide
  have ve := val_ne he
  by_cases hr : n = 267#u64 ∧ asked = true
  · have hv : n.val = 267 := by rw [hr.1]; rfl
    refine ⟨.RequestRejected, by simp [h0, h1, h2, h7, hc, he, hr.1, hr.2], ?_⟩
    rw [hv, hr.2]; decide
  refine ⟨.NoError, ?_, ?_⟩
  · have : ¬ ((n = 267#u64) && asked) = true := by simpa using hr
    simp [h0, h1, h2, h7, hc, he, this]
  · have n0 : n.val ≠ 512 := v0
    simp only [n0, ↓reduceIte]
    rw [server_meaning n.val asked v1 v2 v7 vc ve (fun h => by
      cases asked
      · rfl
      · exact absurd ⟨UScalar.eq_of_val_eq (by rw [h]; rfl), rfl⟩ hr)]
    rfl

theorem live_stop (h : Rel c s a) (closed : a.closed = false) (w : U64)
    (err : fictionet_engine_http3.Error)
    (ready : Http3Engine.InputReady c a (.stop w.val (error err))) :
    ∃ o, Http3.prepare_live s (.Stop w err) = ok o ∧ Prepared c s a (.stop w.val (error err)) o := by
  obtain ⟨n, hn, hnv⟩ := code_le err
  simp only [Http3.prepare_live, Http3.prepare_stop, send_direction_spec h.toCore, hn, bind_ok]
  by_cases hgo : Http3Engine.VarInt w.val ∧ Http3Engine.ProviderApplicationError (error err) ∧
      Http3Engine.ProviderSendDirection c.role w.val
  · have hcond : (decide (w ≤ fictionet_engine_http3.VARINT_MAX) && decide (n ≤ fictionet_engine_http3.VARINT_MAX) &&
        decide (Http3Engine.ProviderSendDirection c.role w.val)) = true := by
      simp [(varint_le w).mpr hgo.1, hnv.mpr hgo.2.1, hgo.2.2]
    rw [hcond]
    simp only [↓reduceIte]
    have cstep := Http3Engine.CoreStep.stop (c := c) a w.val (error err) hgo.1 hgo.2.1 hgo.2.2
    obtain ⟨rs, o, hrs, hids, hnd, hst, ho, hm⟩ := find_row h.toCore w
    rw [ho, bind_ok]
    cases o with
    | none =>
      have e : Http3Engine.receiveStop c a w.val (error err) = a := by simp [Http3Engine.receiveStop, hm.1]
      rw [e] at cstep
      exact ⟨_, rfl, some_of h closed ready cstep (Or.inl closed) (charge_same h.toCore rfl rfl rfl rfl)
        fun _ => ⟨s, rfl, rfl, h.toCore⟩⟩
    | some k =>
      obtain ⟨hk, hw, hs⟩ := hm
      simp only [Http3Rows.get_spec _ s.rows rs hrs k hk, bind_ok, critical_kind_spec]
      rcases kind_cases rs[k.val].2.kind with hc | hq | hr
      · have e : Http3Engine.receiveStop c a w.val (error err) =
            Http3Engine.connectionError a (error .ClosedCritical) := by
          rcases hc with hc | hc | hc <;> simp [Http3Engine.receiveStop, hs, row, hc, error]
        rw [e] at cstep
        obtain ⟨p, hp, hpre⟩ := error_prepared h closed ready .ClosedCritical cstep
        exact ⟨some p, by simp [hc, hp], hpre⟩
      · have hnc : ¬ (kind rs[k.val].2.kind = .control ∨ kind rs[k.val].2.kind = .encoder ∨
            kind rs[k.val].2.kind = .decoder) := by
          rcases hq with hq | hq | hq <;> simp [hq]
        have e : Http3Engine.receiveStop c a w.val (error err) = a := by
          rcases hq with hq | hq | hq <;> simp [Http3Engine.receiveStop, hs, row, hq]
        rw [e] at cstep
        exact ⟨some (.Nothing, s.charge), by simp [hnc, quiet_kind_spec, hq],
          some_of h closed ready cstep (Or.inl closed) (charge_same h.toCore rfl rfl rfl rfl)
            fun _ => ⟨s, rfl, rfl, h.toCore⟩⟩
      · -- A request row: only a server has one (`Core.clientRequests`).
        have hnc : ¬ (kind rs[k.val].2.kind = .control ∨ kind rs[k.val].2.kind = .encoder ∨
            kind rs[k.val].2.kind = .decoder) := by simp [hr]
        have server : c.role = .server := h.clientRequests _ _ hs (by simpa [row] using hr)
        obtain ⟨_, hloc, _⟩ := h.requestsOpen _ _ hs (by simpa [row] using hr)
        obtain ⟨n2, hn2, hn2v⟩ := error_code_spec err
        rw [hn] at hn2
        simp only [ok.injEq] at hn2
        subst hn2
        obtain ⟨code, hcode, hpc⟩ := peer_code_spec server rs[k.val].2 hr err n hn2v
        set v := rs[k.val].2 with hv
        let v' : fictionet_engine_http3.Row :=
          { v with sending_open := false,
                   peer_asked_rejected := v.peer_asked_rejected || (error code == .requestRejected) }
        have e : Http3Engine.receiveStop c a w.val (error err) =
            Http3Engine.emit (Http3Engine.putStream a w.val (row v'))
              (if v.sending_open then [.reset w.val (error code)] else []) [] := by
          have hk' : (row v).kind = .request := by simpa [row] using hr
          simp only [Http3Engine.receiveStop, hs, hk', hpc]
          simp [server, row, v', hr]
        rw [e] at cstep
        obtain ⟨r', hr', hc⟩ := set_core h.toCore rs hrs hnd hids hst k hk v' (by simp [v', hv])
          (fun _ hro => (request_row_facts h.toCore hs hr (by simpa [v', hv] using hro)).2)
          (fun hl => by rw [hw] at hl; rw [hloc] at hl; cases hl)
          (fun hq => by
            have := held_pending h.toCore hnd hst k.val hk (by simpa [v', hv] using hq)
            simpa [v', hv] using this)
          (by simpa [v', hv] using held_valid h.toCore hnd hst k.val hk)
        rw [hw] at hc
        cases hsend : v.sending_open with
        | true =>
          obtain ⟨ch, hch, hA, hM, hU⟩ := plus_mandatory_spec h 1#u64 (by simp)
          refine ⟨some (.RequestStop k w v' true code, ch), ?_,
            some_of (a' := Http3Engine.emit (Http3Engine.putStream a w.val (row v')) [.reset w.val (error code)] [])
              h closed ready (by simpa [hsend] using cstep) (Or.inl closed)
              ⟨?_, ?_, ?_, quiet_of h.toCore rfl rfl, ?_, ?_⟩ fun b => ?_⟩
          · simp [hnc, quiet_kind_spec, hr, hcode, is_rejected_spec, ← hv, hsend, hch, v']
          · simp only [Http3Engine.emit, Http3Engine.putStream, app_snoc, hA, h.application]
            simp [Output.Mandatory]
          · rw [deferred_emit, deferred_putStream]
            simp only [Http3Engine.emit, Http3Engine.putStream, man_snoc, hM, h.mandatory]
            simp [Output.Mandatory, Output.lower]
            omega
          · simp only [Http3Engine.emit, Http3Engine.putStream, List.append_nil, hU]; exact h.upperCharge
          · simp only [Http3Engine.emit, Http3Engine.putStream, items_snoc, hA, h.applicationItems]
            simp [Output.Mandatory]
          · simp only [Http3Engine.emit, Http3Engine.putStream, List.append_nil, hU]; exact h.upperItems
          · have b' : Output.Bounded (capacity s.config)
                (Http3Engine.emit (Http3Engine.putStream a w.val (row v')) [.reset w.val (error code)] []) := by
              simpa [hsend] using b
            obtain ⟨s2, hs2, hc2, hr2⟩ := command_core hc (.Reset w code)
              ⟨b'.1, b'.2.1, b'.2.2.2.2.1⟩ (fun _ => rfl)
            refine ⟨s2, ?_, hc2, by simpa [hsend, lower] using hr2⟩
            simp only [Http3.commit]
            unfold Http3.request_stop
            rw [hr', bind_ok]
            simpa using hs2
        | false =>
          have same : ({ v with peer_asked_rejected := v.peer_asked_rejected ||
              (error code == .requestRejected) } : fictionet_engine_http3.Row) = v' := by
            simp only [v']
            rw [hsend]
          have e2 : Http3Engine.emit (Http3Engine.putStream a w.val (row v')) [] [] =
              Http3Engine.putStream a w.val (row v') := emit_nil _
          refine ⟨some (.RequestStop k w v' false code, s.charge), ?_,
            some_of (a' := Http3Engine.putStream a w.val (row v'))
              h closed ready (by simpa [hsend, e2] using cstep) (Or.inl closed)
              (charge_same h.toCore rfl rfl rfl rfl) fun _ => ?_⟩
          · rw [← same]
            simp [hnc, quiet_kind_spec, hr, hcode, is_rejected_spec, ← hv, hsend]
          · refine ⟨{ s with rows := r' }, ?_, rfl, hc⟩
            simp only [Http3.commit]
            unfold Http3.request_stop
            rw [hr', bind_ok]
            rfl
  · have hcond : (decide (w ≤ fictionet_engine_http3.VARINT_MAX) && decide (n ≤ fictionet_engine_http3.VARINT_MAX) &&
        decide (Http3Engine.ProviderSendDirection c.role w.val)) = false := by
      rw [Bool.eq_false_iff]; intro hc; apply hgo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨(varint_le w).mp hc.1.1, hnv.mp hc.1.2, hc.2⟩
    rw [hcond]
    refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp)⟩
    cases hc with
    | stop _ _ provider wire direction => exact hgo ⟨provider, wire, direction⟩

theorem unknown_fits_spec (s : Engine ROWS LOWER UPPER) (n : U64) :
    Http3.unknown_fits s n =
      ok (decide (s.unknown_bytes.val + n.val ≤ s.config.maximum_unknown_bytes.val)) := by
  unfold Http3.unknown_fits
  by_cases hgt : s.unknown_bytes > s.config.maximum_unknown_bytes
  · have := (u64_lt _ _).mp hgt
    simp only [hgt, ↓reduceIte, ok.injEq]
    symm; rw [decide_eq_false_iff_not]; omega
  · have hle : s.unknown_bytes.val ≤ s.config.maximum_unknown_bytes.val := by
      have := (u64_lt _ _).not.mp hgt; omega
    obtain ⟨d, hd, hdv⟩ := u64_sub s.config.maximum_unknown_bytes s.unknown_bytes hle
    simp only [hgt, ↓reduceIte, hd, bind_ok, ok.injEq, decide_eq_decide]
    rw [u64_le, hdv]
    omega

/-- `CoreStep.ignored`: octets of an unknown stream type, named by their
count. -/
theorem live_unknown (h : Rel c s a) (closed : a.closed = false) (w n : U64) (bytes : Http3Engine.Bytes)
    (hlen : bytes.length = n.val)
    (ready : Http3Engine.InputReady c a (.unknownData w.val bytes)) :
    ∃ o, Http3.prepare_live s (.UnknownData w n) = ok o ∧ Prepared c s a (.unknownData w.val bytes) o := by
  simp only [Http3.prepare_live, Http3.prepare_unknown]
  by_cases hbig : n > fictionet_engine_http3.VARINT_MAX
  · refine ⟨none, by simp [hbig], none_of (fun a' hc => ?_) (by simp) (by simp)⟩
    cases hc with
    | ignored _ _ _ lb =>
      rw [hlen] at lb
      have h1 := (u64_le _ _).mp ((varint_le n).mpr lb)
      have h2 := (u64_lt _ _).mp hbig
      omega
  have hvar : Http3Engine.VarInt bytes.length := by
    rw [hlen]; exact (varint_le n).mp (by rw [u64_le]; have := (u64_lt _ _).not.mp hbig; omega)
  simp only [hbig, ↓reduceIte]
  obtain ⟨rs, o, hrs, hids, hnd, hst, ho, hm⟩ := find_row h.toCore w
  rw [ho, bind_ok]
  cases o with
  | none =>
    refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp)⟩
    cases hc with
    | ignored _ _ valid =>
      obtain ⟨r, hr, _⟩ := valid
      rw [hm.1] at hr; cases hr
  | some k =>
    obtain ⟨hk, hw, hs⟩ := hm
    simp only [Http3Rows.get_spec _ s.rows rs hrs k hk, bind_ok, is_ignored_spec]
    by_cases hig : kind rs[k.val].2.kind = .ignored
    · simp only [hig, decide_true, ↓reduceIte, unknown_fits_spec, bind_ok]
      have cstep := Http3Engine.CoreStep.ignored (c := c) a w.val bytes ⟨_, hs, by simpa [row] using hig⟩ hvar
      rw [hlen] at cstep
      by_cases hfit : s.unknown_bytes.val + n.val ≤ s.config.maximum_unknown_bytes.val
      · have hfit' : a.unknownBytes + n.val ≤ c.maximumUnknownBytes := by
          rw [h.unknownBytes, h.config.unknownBytes]; exact hfit
        have e : Http3Engine.receiveUnknown c a n.val = { a with unknownBytes := a.unknownBytes + n.val } := by
          simp [Http3Engine.receiveUnknown, hfit']
        rw [e] at cstep
        have hmax := u64_val_lt s.config.maximum_unknown_bytes
        obtain ⟨z, hz, hzv⟩ := u64_add s.unknown_bytes n (by omega)
        refine ⟨some (.CountUnknown n, s.charge), by simp [hfit],
          some_of h closed ready cstep (Or.inl closed) (charge_same h.toCore rfl rfl rfl rfl)
            fun _ => ⟨{ s with unknown_bytes := z }, by simp [Http3.commit, hz], rfl, ?_⟩⟩
        exact { h.toCore with
          unknownBytes := by rw [hzv, h.unknownBytes]
          unfilled := by unfilled_of h.unfilled }
      · have hfit' : ¬ a.unknownBytes + n.val ≤ c.maximumUnknownBytes := by
          rw [h.unknownBytes, h.config.unknownBytes]; exact hfit
        have e : Http3Engine.receiveUnknown c a n.val = Http3Engine.connectionError a (error .ExcessiveLoad) := by
          simp [Http3Engine.receiveUnknown, hfit', error]
        rw [e] at cstep
        obtain ⟨p, hp, hpre⟩ := error_prepared h closed ready .ExcessiveLoad cstep
        exact ⟨some p, by simp [hfit, hp], hpre⟩
    · simp only [hig, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp)⟩
      cases hc with
      | ignored _ _ valid =>
        obtain ⟨r, hr, hk'⟩ := valid
        rw [hs] at hr; cases hr
        exact hig (by simpa [row] using hk')

/-! ## A fault the byte reader found -/

/-- `CodecFault` on an engine row of kind `k`: no engine row is a push. -/
def RowFault (k : fictionet_engine_http3.Kind) (f : Http3Engine.Fault) : Prop :=
  (f.error = .frame ∧ f.scope = .connection ∧ (kind k = .control ∨ kind k = .request)) ∨
  (f.error = .encoderStream ∧ f.scope = .connection ∧ kind k = .encoder) ∨
  (f.error = .decoderStream ∧ f.scope = .connection ∧ kind k = .decoder) ∨
  (f.error = .decompression ∧ kind k = .request)

instance (k : fictionet_engine_http3.Kind) (f : Http3Engine.Fault) : Decidable (RowFault k f) := by
  unfold RowFault; infer_instance

/-- `RowFault` is the condition `CodecFault` puts on the row. -/
theorem rowFault_iff (k : fictionet_engine_http3.Kind) (f : Http3Engine.Fault) :
    RowFault k f ↔
      ((f.error = .frame ∧ f.scope = .connection ∧
          (kind k = .control ∨ kind k = .request ∨ ∃ p, kind k = .push p)) ∨
        (f.error = .encoderStream ∧ f.scope = .connection ∧ kind k = .encoder) ∨
        (f.error = .decoderStream ∧ f.scope = .connection ∧ kind k = .decoder) ∨
        (f.error = .decompression ∧ (kind k = .request ∨ ∃ p, kind k = .push p))) := by
  cases k <;> simp [RowFault, kind]

theorem codec_fault_spec (k : fictionet_engine_http3.Kind) (f : fictionet_engine_http3.Fault) :
    fictionet_engine_http3.codec_fault k f = ok (decide (RowFault k (fault f))) := by
  obtain ⟨e, sc⟩ := f
  unfold fictionet_engine_http3.codec_fault
  cases sc <;> cases e <;> cases k <;>
    simp [RowFault, kind, fault, error, scope, fictionet_engine_http3.is_request,
      fictionet_engine_http3.is_control, fictionet_engine_http3.is_encoder, fictionet_engine_http3.is_decoder]

/-- `malformed`: a fault on a stream the reader still reads closes the
connection (the engine escalates every fault, RFC 9114 section 8); any
other fault has no step. -/
theorem live_malformed (h : Rel c s a) (closed : a.closed = false) (w : U64) (f : fictionet_engine_http3.Fault)
    (ready : Http3Engine.InputReady c a (.malformed w.val (fault f))) :
    ∃ o, Http3.prepare_live s (.Malformed w f) = ok o ∧ Prepared c s a (.malformed w.val (fault f)) o := by
  simp only [Http3.prepare_live, Http3.prepare_malformed]
  obtain ⟨rs, o, hrs, hids, hnd, hst, ho, hm⟩ := find_row h.toCore w
  rw [ho, bind_ok]
  cases o with
  | none =>
    refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp)⟩
    cases hc with
    | malformed _ _ valid _ _ =>
      obtain ⟨r, hr, _⟩ := valid
      rw [hm.1] at hr; cases hr
  | some k =>
    obtain ⟨hk, hw, hs⟩ := hm
    simp only [Http3Rows.get_spec _ s.rows rs hrs k hk, bind_ok]
    cases hro : rs[k.val].2.receiving_open with
    | false =>
      refine ⟨none, by simp, none_of (fun a' hc => ?_) (by simp) (by simp)⟩
      cases hc with
      | malformed _ _ _ _ source =>
        obtain ⟨r, hr, hro'⟩ := source
        rw [hs] at hr; cases hr
        simp [row, hro] at hro'
    | true =>
      simp only [↓reduceIte, codec_fault_spec, bind_ok]
      by_cases hf : RowFault rs[k.val].2.kind (fault f)
      · have valid : Http3Engine.CodecFault a w.val (fault f) := ⟨_, hs, by simpa [row] using (rowFault_iff _ _).mp hf⟩
        have cstep := Http3Engine.CoreStep.malformed (c := c) a w.val (fault f) valid true
          ⟨_, hs, by simpa [row] using hro⟩
        have e : Http3Engine.faultResult c a w.val (fault f) true =
            Http3Engine.connectionError a (error f.error) := by
          simp [Http3Engine.faultResult, fault]
        rw [e] at cstep
        obtain ⟨p, hp, hpre⟩ := error_prepared h closed ready f.error cstep
        exact ⟨some p, by simp [hf, hp], hpre⟩
      · refine ⟨none, by simp [hf], none_of (fun a' hc => ?_) (by simp) (by simp)⟩
        cases hc with
        | malformed _ _ valid _ _ =>
          obtain ⟨r, hr, hv⟩ := valid
          rw [hs] at hr; cases hr
          exact hf ((rowFault_iff _ _).mpr (by simpa [row] using hv))

end Http3EngineRefines
