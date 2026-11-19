import Http3EngineRefines.FrameStep
import Http3EngineRefines.FrameFits

/-! # The peer's first SETTINGS

Both sides of `first_settings` (`controlFrame` on `.settings` before any
SETTINGS, RFC 9114 sections 7.2.4, 7.2.4.1 and 7.2.4.2, RFC 9204 section
3.2.3): a setting HTTP/2 reserved, or a repeated one when the reader rejects
duplicates, is H3_SETTINGS_ERROR; a nonzero table capacity already in force
cannot change (H3_QPACK_DECODER_STREAM_ERROR); a client whose early data was
accepted needs settings compatible with the remembered ones
(H3_SETTINGS_ERROR); otherwise the row has seen SETTINGS and the values are
the peer's settings. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-- With every entry a variable-length integer, the entries are well formed
exactly when none is reserved. -/
theorem settings_wellFormed {sf : fictionet_engine_http3.SettingsFrame} {ss : List Http3Spec.Setting}
    (hv : ∀ x ∈ ss, Http3Engine.VarInt x.id ∧ Http3Engine.VarInt x.value)
    (hr : sf.reserved = ss.any (fun x => Http3Spec.isReservedH2Setting x.id)) :
    Http3Engine.SettingsWellFormed ss ↔ sf.reserved = false := by
  rw [hr, List.any_eq_false]
  constructor
  · intro h x hx
    simp [(h x hx).2.2]
  · intro h x hx
    exact ⟨(hv x hx).1, (hv x hx).2, by simpa using h x hx⟩

theorem row_seen (v : fictionet_engine_http3.Row) :
    row { v with settings_seen := true } = { row v with settingsSeen := true } := rfl

/-- The first SETTINGS on the peer's control stream, both sides. -/
theorem settings_prepared {w : Nat} {r : Http3Engine.Stream} {sf : fictionet_engine_http3.SettingsFrame}
    {v : Http3Engine.Frame} {d x rp : Bool} (h : Rel c s a) (closed : a.closed = false)
    (ready : Http3Engine.InputReady c a (.frame w v d x rp))
    (hf : FrameRel (.Settings sf) v) (found : a.streams w = some r)
    (source : Http3Engine.FramedSource r)
    (he : Http3Engine.receiveFrame c a w v d x rp = Http3Engine.controlFrame c a w r v d)
    (rs : Entries) (hrs : Http3Rows.Holds s.rows rs) (hnd : (rs.map (·.1.val)).Nodup)
    (hids : a.streamIds = rs.map (·.1.val)) (hst : ∀ id, a.streams id = lookup rs id)
    (k : Usize) (hk : k.val < rs.length) (hw : rs[k.val].1.val = w) (hr : r = row rs[k.val].2)
    (hctl : rs[k.val].2.kind = .Control) (seen : r.settingsSeen = false) :
    ∃ p, Http3.first_settings s k rs[k.val].2 sf d = ok p ∧ PreparedTo c s a (.frame w v d x rp) p (Http3Engine.receiveFrame c a w v d x rp) := by
  have cstep := frame_step (c := c) d x rp hf found source
  obtain ⟨ss, rfl, hv, _, hval, hres, hdis⟩ := hf
  rw [he] at cstep ⊢
  have wf := settings_wellFormed hv hres
  have hfresh : Http3Engine.settingsValues ss = settings sf.values := hval.symm
  unfold Http3.first_settings
  -- A reserved setting, or a rejected repeat.
  split
  · rename_i hc
    have bad : sf.reserved = true ∨ (d = true ∧ sf.distinct = false) := by simpa using hc
    have hbad : ¬ Http3Engine.SettingsWellFormed ss ∨
        (d = true ∧ ¬ (ss.map Http3Spec.Setting.id).Nodup) := by
      rcases bad with b | ⟨b1, b2⟩
      · left; rw [wf, b]; simp
      · right; refine ⟨b1, ?_⟩; rw [hdis] at b2; simpa using b2
    have e : Http3Engine.controlFrame c a w r (.settings ss) d = Http3Engine.connectionError a (error .Settings) := by
      unfold Http3Engine.controlFrame
      simp only [seen, error]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp)), ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
        ite_eq_left_of_eq_true _ _ (eq_true hbad)]
    rw [e] at cstep ⊢
    exact error_to h closed ready .Settings cstep
  rename_i hc0
  have bad : ¬ (sf.reserved = true ∨ (d = true ∧ sf.distinct = false)) := by simpa using hc0
  have hgood : ¬ (¬ Http3Engine.SettingsWellFormed ss ∨
      (d = true ∧ ¬ (ss.map Http3Spec.Setting.id).Nodup)) := by
    rintro (b | ⟨b1, b2⟩)
    · exact b (wf.mpr (by cases hr1 : sf.reserved <;> simp_all))
    · rw [hdis] at bad
      exact bad (Or.inr ⟨b1, by simpa using b2⟩)
  -- A nonzero table capacity in force cannot change.
  have hold : a.peerSettings.table = s.peer_settings.table.val := by rw [h.peerSettings]; rfl
  have hnew : (Http3Engine.settingsValues ss).table = sf.values.table.val := by rw [hfresh]; rfl
  split
  · rename_i hc
    have tbad : s.peer_settings.table.val ≠ 0 ∧ sf.values.table.val ≠ s.peer_settings.table.val := by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, u64_eq] at hc
      exact ⟨by simpa using hc.1, hc.2⟩
    have e : Http3Engine.controlFrame c a w r (.settings ss) d =
        Http3Engine.connectionError a (error .DecoderStream) := by
      unfold Http3Engine.controlFrame
      simp only [seen, error]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp)), ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
        ite_eq_right_of_eq_false _ _ (eq_false hgood), ite_eq_left_of_eq_true _ _ (eq_true (by rw [hold, hnew]; exact tbad))]
    rw [e] at cstep ⊢
    exact error_to h closed ready .DecoderStream cstep
  rename_i hc1
  have tgood : ¬ (a.peerSettings.table ≠ 0 ∧ (Http3Engine.settingsValues ss).table ≠ a.peerSettings.table) := by
    rw [hold, hnew]
    rintro ⟨t1, t2⟩
    apply hc1
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, u64_eq]
    exact ⟨by simpa using t1, t2⟩
  obtain ⟨b1, hb1, hb1i⟩ := early_compatible_spec s.remembered sf.values
  simp only [client_spec, hb1, bind_ok]
  -- Accepted early data needs compatible settings.
  have hearly : c.role = .client ∧ a.negotiated.earlyAccepted = true ∧
        ¬ Http3Engine.EarlyCompatible (a.negotiated.remembered.getD {}) (Http3Engine.settingsValues ss) ↔
      (role s.config.role = .client ∧ s.early_accepted = true ∧ b1 = false) := by
    rw [h.config.role, h.earlyAccepted, h.remembered, hfresh, ← hb1i]
    cases b1 <;> simp
  split
  · rename_i hc
    have ebad := hearly.mpr (by simpa using hc)
    have e : Http3Engine.controlFrame c a w r (.settings ss) d =
        Http3Engine.connectionError a (error .Settings) := by
      unfold Http3Engine.controlFrame
      simp only [seen, error]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp)), ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
        ite_eq_right_of_eq_false _ _ (eq_false hgood), ite_eq_right_of_eq_false _ _ (eq_false tgood),
        ite_eq_left_of_eq_true _ _ (eq_true ebad)]
    rw [e] at cstep ⊢
    exact error_to h closed ready .Settings cstep
  rename_i hc2
  have egood : ¬ (c.role = .client ∧ a.negotiated.earlyAccepted = true ∧
      ¬ Http3Engine.EarlyCompatible (a.negotiated.remembered.getD {}) (Http3Engine.settingsValues ss)) :=
    fun e => hc2 (by simpa using hearly.mp e)
  -- The row has seen SETTINGS, and the values are the peer's.
  have e : Http3Engine.controlFrame c a w r (.settings ss) d =
      { Http3Engine.putStream a w { r with settingsSeen := true } with
        settingsReceived := true, peerSettings := Http3Engine.settingsValues ss } := by
    unfold Http3Engine.controlFrame
    simp only [seen]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp)), ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
      ite_eq_right_of_eq_false _ _ (eq_false hgood), ite_eq_right_of_eq_false _ _ (eq_false tgood),
      ite_eq_right_of_eq_false _ _ (eq_false egood)]
  rw [e] at cstep ⊢
  have hctlk : kind rs[k.val].2.kind = .control := by rw [hctl]; rfl
  obtain ⟨r', hr', hcore⟩ := set_core h.toCore rs hrs hnd hids hst k hk
    { rs[k.val].2 with settings_seen := true } rfl
    (by intro hq; simp only [hctlk] at hq; cases hq)
    (fun _ => Or.inl hctlk)
    (fun hq => absurd (held_empty h.toCore hnd hst k.val hk (by rw [hctlk]; simp)) (by simpa using hq))
    (by simpa using held_valid h.toCore hnd hst k.val hk)
  rw [row_seen, ← hr, hw] at hcore
  refine ⟨_, rfl, some_to h closed ready cstep (Or.inl (by simp [Http3Engine.putStream, closed]))
    (charge_same h.toCore rfl rfl rfl rfl) fun _ => ⟨{ s with rows := r', peer_settings := sf.values, settings_received := true }, by simp only [Http3.commit, hr', bind_ok], rfl, ?_⟩⟩
  exact { hcore with
    peerSettings := hfresh
    settingsReceived := rfl
    unfilled := by unfilled_of hcore.unfilled }

end Http3EngineRefines
