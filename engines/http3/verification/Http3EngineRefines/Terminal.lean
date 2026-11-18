import Http3EngineRefines.Opening

/-! # Terminal stream callbacks and unknown stream data

FIN, RESET_STREAM and STOP_SENDING on the streams this engine admits
(RFC 9114 sections 4.1, 6.2 and 6.2.1; RFC 9000 sections 3.1 to 3.5), and
octets of a stream of unknown type, counted toward H3_EXCESSIVE_LOAD
(section 10.5). On a request stream these callbacks need message
processing, which this engine does not take yet: it refuses them. -/

open Aeneas Aeneas.Std Result
open TableProofs (Distinct)
open fictionet_engine_http3 (Http3)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Http3EngineRefines

instance (r : Http3Spec.Role) (n : Nat) : Decidable (Http3Engine.ProviderReceiveDirection r n) := by
  unfold Http3Engine.ProviderReceiveDirection; infer_instance

instance (r : Http3Spec.Role) (n : Nat) : Decidable (Http3Engine.ProviderSendDirection r n) := by
  unfold Http3Engine.ProviderSendDirection; infer_instance

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

theorem receive_direction_spec (h : Rel c s a) (w : U64) :
    fictionet_engine_http3.receive_direction s.config.role w =
      ok (decide (Http3Engine.ProviderReceiveDirection c.role w.val)) := by
  obtain ⟨m, hm, hmv⟩ := u64_rem4 w
  unfold fictionet_engine_http3.receive_direction Http3Engine.ProviderReceiveDirection
  rw [h.config.role]
  cases s.config.role <;> simp [hm, role, u64_lt, u64_eq, hmv]

theorem send_direction_spec (h : Rel c s a) (w : U64) :
    fictionet_engine_http3.send_direction s.config.role w =
      ok (decide (Http3Engine.ProviderSendDirection c.role w.val)) := by
  obtain ⟨m, hm, hmv⟩ := u64_rem4 w
  unfold fictionet_engine_http3.send_direction Http3Engine.ProviderSendDirection
  rw [h.config.role]
  cases s.config.role <;> simp [hm, role, u64_lt, u64_eq, hmv]

theorem critical_kind_spec (k : fictionet_engine_http3.Kind) :
    fictionet_engine_http3.critical_kind k =
      ok (decide (kind k = .control ∨ kind k = .encoder ∨ kind k = .decoder)) := by
  cases k <;> rfl

theorem quiet_kind_spec (k : fictionet_engine_http3.Kind) :
    fictionet_engine_http3.quiet_kind k =
      ok (decide (kind k = .prefix ∨ kind k = .pushPrefix ∨ kind k = .ignored)) := by
  cases k <;> rfl

theorem stream_of_lookup (h : Rel c s a) (w : U64) (v : fictionet_engine_http3.Row)
    (hl : lookup s.rows.rows.val w.val = some v) : a.streams w.val = some (row v) := by
  rw [h.streams, hl]; rfl

theorem stream_none (h : Rel c s a) (w : U64) (hl : lookup s.rows.rows.val w.val = none) :
    a.streams w.val = none := by
  rw [h.streams, hl]; rfl

/-- The row with its receiving half closed, on both sides. -/
theorem close_receiving (h : Rel c s a) (w : U64) (v : fictionet_engine_http3.Row)
    (hl : lookup s.rows.rows.val w.val = some v) (hq : kind v.kind ≠ .request) :
    ∃ s', Http3.set_row s w { v with receiving_open := false } = ok s' ∧
      Rel c s' (Http3Engine.putStream a w.val { row v with receivingOpen := false }) := by
  obtain ⟨t, ht, hd, hlook, hkeys⟩ := set_row_ok s h.distinct w v hl { v with receiving_open := false }
  exact ⟨_, ht, rel_put_old h w v _ t hl hd hlook hkeys rfl (fun hk => absurd hk hq)⟩

/-- `CoreStep.finish` (`receiveFinish`). -/
theorem finish_took (h : Rel c s a) (roomL : a.lower.length < LOWER.val)
    (roomU : a.upper.length < UPPER.val) (w : U64) :
    ∃ b s', Http3.finish s w = ok (b, s') ∧ Took c s a (.finish w.val) b s' := by
  obtain ⟨v, hv, hvv⟩ := varint_le w
  unfold Http3.finish
  simp only [hv, receive_direction_spec h, bind_ok]
  by_cases hgo : Http3Engine.VarInt w.val ∧ Http3Engine.ProviderReceiveDirection c.role w.val
  · obtain ⟨hvar, hdir⟩ := hgo
    have hcond : (decide (w ≤ v) && decide (Http3Engine.ProviderReceiveDirection c.role w.val)) = true := by
      simp [hvv.mpr hvar, hdir]
    simp only [hcond, ↓reduceIte, row_spec, bind_ok]
    have step := Http3Engine.CoreStep.finish (c := c) a w.val hvar hdir
    cases hl : lookup s.rows.rows.val w.val with
    | none =>
      refine ⟨true, s, rfl, took_step step ?_⟩
      simp only [Http3Engine.receiveFinish, stream_none h w hl]
      exact h
    | some r =>
      have hs := stream_of_lookup h w r hl
      simp only
      cases hro : r.receiving_open with
      | false =>
        refine ⟨true, s, by simp, took_step step ?_⟩
        simp only [Http3Engine.receiveFinish, hs, row, hro, ↓reduceIte]
        exact h
      | true =>
        simp only [↓reduceIte, critical_kind_spec, bind_ok]
        have hpend : (row r).pending = [] := rfl
        have hfin : Http3Engine.receiveFinish c a w.val = Http3Engine.processFinish c a w.val (row r) := by
          simp [Http3Engine.receiveFinish, hs, row, hro]
        cases hk : r.kind with
        | Control | Encoder | Decoder =>
          obtain ⟨s', hs', hr⟩ := connection_error_rel h roomL roomU .ClosedCritical
          refine ⟨true, s', by simp [kind, hs'], took_step step ?_⟩
          rw [hfin]
          simpa [Http3Engine.processFinish, row, kind, hk, error] using hr
        | Prefix | PushPrefix | Ignored =>
          obtain ⟨s', hs', hr⟩ := close_receiving h w r hl (by simp [hk, kind])
          simp only [hk] at hs'
          refine ⟨true, s', by simp [kind, quiet_kind_spec, hk, hs'], took_step step ?_⟩
          rw [hfin]
          simpa [Http3Engine.processFinish, row, kind, hk] using hr
        | Request =>
          exact ⟨false, s, by simp [kind, quiet_kind_spec, hk], took_refused⟩
  · have hcond : (decide (w ≤ v) && decide (Http3Engine.ProviderReceiveDirection c.role w.val)) = false := by
      rw [Bool.eq_false_iff]; intro hc; apply hgo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨hvv.mp hc.1, hc.2⟩
    exact ⟨false, s, by simp only [hcond, Bool.false_eq_true, ↓reduceIte], took_refused⟩

/-- `CoreStep.reset` (`receiveReset`). -/
theorem reset_took (h : Rel c s a) (roomL : a.lower.length < LOWER.val)
    (roomU : a.upper.length < UPPER.val) (w : U64) (e : fictionet_engine_http3.Error) :
    ∃ b s', Http3.reset s w e = ok (b, s') ∧ Took c s a (.reset w.val (error e)) b s' := by
  obtain ⟨v, hv, hvv⟩ := varint_le w
  obtain ⟨n, hn, hnv⟩ := error_code_spec e
  have hcode : (n ≤ v) ↔ Http3Engine.ProviderApplicationError (error e) := by
    obtain ⟨v', hv', hv'v⟩ := varint_le n
    rw [hv] at hv'; simp only [ok.injEq] at hv'; subst hv'
    rw [hv'v, Http3Engine.ProviderApplicationError, hnv]
  unfold Http3.reset
  simp only [hv, hn, receive_direction_spec h, bind_ok]
  by_cases hgo : Http3Engine.VarInt w.val ∧ Http3Engine.ProviderApplicationError (error e) ∧
      Http3Engine.ProviderReceiveDirection c.role w.val
  · obtain ⟨hvar, hwire, hdir⟩ := hgo
    have hcond : (decide (w ≤ v) && decide (n ≤ v) &&
        decide (Http3Engine.ProviderReceiveDirection c.role w.val)) = true := by
      simp [hvv.mpr hvar, hcode.mpr hwire, hdir]
    simp only [hcond, ↓reduceIte, row_spec, bind_ok]
    have step := Http3Engine.CoreStep.reset (c := c) a w.val (error e) hvar hwire hdir
    cases hl : lookup s.rows.rows.val w.val with
    | none =>
      refine ⟨true, s, rfl, took_step step ?_⟩
      simp only [Http3Engine.receiveReset, stream_none h w hl]
      exact h
    | some r =>
      have hs := stream_of_lookup h w r hl
      simp only [critical_kind_spec, bind_ok]
      cases hk : r.kind with
      | Control | Encoder | Decoder =>
        obtain ⟨s', hs', hr⟩ := connection_error_rel h roomL roomU .ClosedCritical
        refine ⟨true, s', by simp [kind, hs'], took_step step ?_⟩
        simpa [Http3Engine.receiveReset, hs, row, kind, hk, error] using hr
      | Prefix | PushPrefix | Ignored =>
        obtain ⟨s', hs', hr⟩ := close_receiving h w r hl (by simp [hk, kind])
        simp only [hk] at hs'
        refine ⟨true, s', by simp [kind, quiet_kind_spec, hk, hs'], took_step step ?_⟩
        simpa [Http3Engine.receiveReset, hs, row, kind, hk] using hr
      | Request =>
        exact ⟨false, s, by simp [kind, quiet_kind_spec, hk], took_refused⟩
  · have hcond : (decide (w ≤ v) && decide (n ≤ v) &&
        decide (Http3Engine.ProviderReceiveDirection c.role w.val)) = false := by
      rw [Bool.eq_false_iff]; intro hc; apply hgo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨hvv.mp hc.1.1, hcode.mp hc.1.2, hc.2⟩
    exact ⟨false, s, by simp only [hcond, Bool.false_eq_true, ↓reduceIte], took_refused⟩

/-- `CoreStep.stop` (`receiveStop`). -/
theorem stop_took (h : Rel c s a) (roomL : a.lower.length < LOWER.val)
    (roomU : a.upper.length < UPPER.val) (w : U64) (e : fictionet_engine_http3.Error) :
    ∃ b s', Http3.stop s w e = ok (b, s') ∧ Took c s a (.stop w.val (error e)) b s' := by
  obtain ⟨v, hv, hvv⟩ := varint_le w
  obtain ⟨n, hn, hnv⟩ := error_code_spec e
  have hcode : (n ≤ v) ↔ Http3Engine.ProviderApplicationError (error e) := by
    obtain ⟨v', hv', hv'v⟩ := varint_le n
    rw [hv] at hv'; simp only [ok.injEq] at hv'; subst hv'
    rw [hv'v, Http3Engine.ProviderApplicationError, hnv]
  unfold Http3.stop
  simp only [hv, hn, send_direction_spec h, bind_ok]
  by_cases hgo : Http3Engine.VarInt w.val ∧ Http3Engine.ProviderApplicationError (error e) ∧
      Http3Engine.ProviderSendDirection c.role w.val
  · obtain ⟨hvar, hwire, hdir⟩ := hgo
    have hcond : (decide (w ≤ v) && decide (n ≤ v) &&
        decide (Http3Engine.ProviderSendDirection c.role w.val)) = true := by
      simp [hvv.mpr hvar, hcode.mpr hwire, hdir]
    simp only [hcond, ↓reduceIte, row_spec, bind_ok]
    have step := Http3Engine.CoreStep.stop (c := c) a w.val (error e) hvar hwire hdir
    cases hl : lookup s.rows.rows.val w.val with
    | none =>
      refine ⟨true, s, rfl, took_step step ?_⟩
      simp only [Http3Engine.receiveStop, stream_none h w hl]
      exact h
    | some r =>
      have hs := stream_of_lookup h w r hl
      simp only [critical_kind_spec, bind_ok]
      cases hk : r.kind with
      | Control | Encoder | Decoder =>
        obtain ⟨s', hs', hr⟩ := connection_error_rel h roomL roomU .ClosedCritical
        refine ⟨true, s', by simp [kind, hs'], took_step step ?_⟩
        simpa [Http3Engine.receiveStop, hs, row, kind, hk, error] using hr
      | Prefix | PushPrefix | Ignored =>
        refine ⟨true, s, by simp [kind, quiet_kind_spec, hk], took_step step ?_⟩
        simpa [Http3Engine.receiveStop, hs, row, kind, hk] using h
      | Request =>
        exact ⟨false, s, by simp [kind, quiet_kind_spec, hk], took_refused⟩
  · have hcond : (decide (w ≤ v) && decide (n ≤ v) &&
        decide (Http3Engine.ProviderSendDirection c.role w.val)) = false := by
      rw [Bool.eq_false_iff]; intro hc; apply hgo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨hvv.mp hc.1.1, hcode.mp hc.1.2, hc.2⟩
    exact ⟨false, s, by simp only [hcond, Bool.false_eq_true, ↓reduceIte], took_refused⟩

theorem unknown_fits_spec (s : Engine ROWS LOWER UPPER) (n : U64) :
    Http3.unknown_fits s n =
      ok (decide (s.unknown_bytes.val + n.val ≤ s.config.maximum_unknown_bytes.val)) := by
  unfold Http3.unknown_fits
  by_cases hgt : s.unknown_bytes > s.config.maximum_unknown_bytes
  · have := (u64_lt _ _).mp hgt
    simp only [hgt, ↓reduceIte, ok.injEq]
    symm; rw [decide_eq_false_iff_not]; omega
  · have hle : s.unknown_bytes.val ≤ s.config.maximum_unknown_bytes.val := by
      have := (u64_lt s.config.maximum_unknown_bytes s.unknown_bytes).not.mp hgt; omega
    obtain ⟨z, hz, hzv⟩ := u64_sub s.config.maximum_unknown_bytes s.unknown_bytes hle
    simp only [hgt, ↓reduceIte, hz, bind_ok, ok.injEq]
    exact decide_eq_decide.mpr (by rw [u64_le, hzv]; omega)

/-- `CoreStep.ignored`: octets of an unknown stream type (`receiveUnknown`). -/
theorem unknown_data_took (h : Rel c s a) (roomL : a.lower.length < LOWER.val)
    (roomU : a.upper.length < UPPER.val) (w n : U64) (bytes : Http3Engine.Bytes)
    (hlen : bytes.length = n.val) :
    ∃ b s', Http3.unknown_data s w n = ok (b, s') ∧ Took c s a (.unknownData w.val bytes) b s' := by
  unfold Http3.unknown_data
  simp only [row_spec, bind_ok]
  cases hl : lookup s.rows.rows.val w.val with
  | none => exact ⟨false, s, by simp, took_refused⟩
  | some r =>
    cases hk : r.kind with
    | Prefix | Request | Control | Encoder | Decoder | PushPrefix =>
      exact ⟨false, s, by simp [hk], took_refused⟩
    | Ignored =>
      have valid : ∃ r', a.streams w.val = some r' ∧ r'.kind = .ignored :=
        ⟨row r, stream_of_lookup h w r hl, by simp [row, hk, kind]⟩
      have step := Http3Engine.CoreStep.ignored (c := c) a w.val bytes valid
      simp only [hk, ↓reduceIte, unknown_fits_spec, bind_ok]
      by_cases hfit : s.unknown_bytes.val + n.val ≤ s.config.maximum_unknown_bytes.val
      · obtain ⟨z, hz, hzv⟩ := u64_add s.unknown_bytes n (by have := s.config.maximum_unknown_bytes.hmax; scalar_tac)
        refine ⟨true, { s with unknown_bytes := z }, by simp [hfit, hz], took_step step ?_⟩
        have e : Http3Engine.receiveUnknown c a bytes.length =
            { a with unknownBytes := a.unknownBytes + bytes.length } := by
          unfold Http3Engine.receiveUnknown
          have hc : (a.unknownBytes + bytes.length ≤ c.maximumUnknownBytes) = True :=
            eq_true (by rw [h.unknownBytes, hlen, h.config.unknownBytes]; exact hfit)
          simp only [hc, ↓reduceIte]
        rw [e]
        exact { h with unknownBytes := by rw [hzv, h.unknownBytes, hlen] }
      · obtain ⟨s', hs', hr⟩ := connection_error_rel h roomL roomU .ExcessiveLoad
        refine ⟨true, s', by simp [hfit, hs'], took_step step ?_⟩
        have e : Http3Engine.receiveUnknown c a bytes.length =
            Http3Engine.connectionError a (error .ExcessiveLoad) := by
          unfold Http3Engine.receiveUnknown
          have hc : (a.unknownBytes + bytes.length ≤ c.maximumUnknownBytes) = False :=
            eq_false (by rw [h.unknownBytes, hlen, h.config.unknownBytes]; exact hfit)
          simp only [hc, ↓reduceIte]
          rfl
        rw [e]; exact hr

end Http3EngineRefines
