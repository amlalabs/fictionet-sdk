import Http3EngineRefines.RowSteps

/-! # The end of a peer stream's halves, and unknown stream octets

Both sides of `prepare_live` for `finish` (`receiveFinish`), `reset`
(`receiveReset`), `stop` (`receiveStop`) and `unknownData` (`receiveUnknown`).
A critical stream's end is H3_CLOSED_CRITICAL_STREAM (RFC 9114 section
6.2.1); a stream whose type has not arrived, a push prefix or an unknown
type stops receiving (sections 6.2 and 9); octets of an unknown type count
toward H3_EXCESSIVE_LOAD (section 10.5). A request row's FIN, RESET_STREAM
or STOP_SENDING (sections 4.1 and 4.1.2) is the gap `RequestEnding` names. -/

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
        simp only [↓reduceIte, critical_kind_spec, bind_ok]
        have hfin : Http3Engine.receiveFinish c a w.val =
            Http3Engine.processFinish c a w.val (row rs[k.val].2) := by
          simp [Http3Engine.receiveFinish, hs, row, hro]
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
        · have hnc : ¬ (kind rs[k.val].2.kind = .control ∨ kind rs[k.val].2.kind = .encoder ∨
              kind rs[k.val].2.kind = .decoder) := by simp [hr]
          refine ⟨none, by simp [hnc, quiet_kind_spec, hr], Or.inr ⟨row rs[k.val].2, hs, by simpa [row] using hr⟩⟩
  · have hcond : (decide (w ≤ fictionet_engine_http3.VARINT_MAX) &&
        decide (Http3Engine.ProviderReceiveDirection c.role w.val)) = false := by
      rw [Bool.eq_false_iff]; intro hc; apply hgo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨(varint_le w).mp hc.1, hc.2⟩
    rw [hcond]
    refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp)⟩
    cases hc with
    | finish _ provider direction => exact hgo ⟨provider, direction⟩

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
      · have hnc : ¬ (kind rs[k.val].2.kind = .control ∨ kind rs[k.val].2.kind = .encoder ∨
            kind rs[k.val].2.kind = .decoder) := by simp [hr]
        exact ⟨none, by simp [hnc, quiet_kind_spec, hr], Or.inr ⟨row rs[k.val].2, hs, by simpa [row] using hr⟩⟩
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
      · have hnc : ¬ (kind rs[k.val].2.kind = .control ∨ kind rs[k.val].2.kind = .encoder ∨
            kind rs[k.val].2.kind = .decoder) := by simp [hr]
        exact ⟨none, by simp [hnc, quiet_kind_spec, hr], Or.inr ⟨row rs[k.val].2, hs, by simpa [row] using hr⟩⟩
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
      have cstep := Http3Engine.CoreStep.ignored (c := c) a w.val bytes ⟨_, hs, by simpa [row] using hig⟩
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

end Http3EngineRefines
