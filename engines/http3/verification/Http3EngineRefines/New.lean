import Http3EngineRefines.Handle

/-! # `new`: the spec's start

Both sides of `new`. When it returns an engine, the engine is the spec's
`initial` connection under the configuration (`Rel`), and its capacity
meets the spec's floor (`Output.Floor`). When it returns nothing, the
configuration breaks the scalar part of `ConfigValid`, its capacity is
below the floor, or the engine's types or the varint range cannot hold it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

/-- The scalars of `ConfigValid` the engine's configuration carries. -/
def ScalarValid (c : Http3Engine.Config) : Prop :=
  3 ≤ c.maxUnidirectional ∧ 1024 ≤ c.unidirectionalCredit ∧
  (c.role = .server → 100 ≤ c.maxBidirectional ∧ 0 < c.bidirectionalCredit) ∧
  0 < c.pushWaitMilliseconds ∧ 0 < c.idleTimeoutMilliseconds ∧
  0 < c.maximumRememberedPushes ∧ 0 < c.maximumUnknownBytes

theorem scalar_of_valid {c : Http3Engine.Config} (v : Http3Engine.ConfigValid c) : ScalarValid c := by
  obtain ⟨_, _, u, uc, sv, _, pw, it, rp, ub, _⟩ := v
  exact ⟨u, uc, sv, pw, it, rp, ub⟩


theorem config_ok_spec {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config} (hc : ConfigRel cfg c)
    (ROWS LOWER UPPER : Usize) :
    ∃ b, Http3.config_ok ROWS LOWER UPPER cfg = ok b ∧ (b = true ↔ ScalarValid c) := by
  unfold Http3.config_ok Http3.server_ok
  simp only [client_spec, bind_ok]
  have hs : (if decide (role cfg.role = Http3Spec.Role.client) = true then ok true
      else ok (decide (cfg.max_bidirectional ≥ 100#u64) && decide (cfg.bidirectional_credit > 0#u64))) =
      (ok (if decide (role cfg.role = Http3Spec.Role.client) = true then true
        else (decide (cfg.max_bidirectional ≥ 100#u64) && decide (cfg.bidirectional_credit > 0#u64))) :
        Result Bool) := by
    split <;> rfl
  rw [hs, bind_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [ScalarValid, hc.maxUnidirectional, hc.unidirectionalCredit, hc.maxBidirectional,
    hc.bidirectionalCredit, hc.pushWait, hc.idleTimeout, hc.rememberedPushes, hc.unknownBytes, hc.role]
  cases hr : cfg.role <;>
    simp [role, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, u64_le, u64_lt, gt_iff_lt]

theorem fits_spec {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config} (hc : ConfigRel cfg c)
    (ROWS LOWER UPPER : Usize) :
    ∃ b, Http3.fits ROWS LOWER UPPER cfg = ok b ∧
      (b = true ↔ Small cfg ∧ Output.Floor c (capacity cfg) ∧ Fits ROWS LOWER UPPER cfg) := by
  unfold Http3.fits
  have hv := varint_val
  by_cases hs : cfg.capacity.lower.val < 2 ^ 62 ∧ cfg.capacity.mandatory.val < 2 ^ 62 ∧
      cfg.capacity.upper.val < 2 ^ 62 ∧ cfg.capacity.lower_items.val < 2 ^ 62 ∧
      cfg.capacity.upper_items.val < 2 ^ 62 ∧ cfg.settings_count.val < 2 ^ 62 ∧
      cfg.field_max.val < 2 ^ 62 ∧ cfg.max_bidirectional.val < 2 ^ 62 ∧
      cfg.max_unidirectional.val < 2 ^ 62 ∧ cfg.maximum_local_streams.val < 2 ^ 62 ∧
      cfg.table_capacity_bytes.val < 2 ^ 62
  · obtain ⟨h1, h2, h3, h1i, h3i, h4, h5, h6, h7, h8, h9⟩ := hs
    have hcond : (((((((((((cfg.capacity.lower <= fictionet_engine_http3.VARINT_MAX) &&
        (cfg.capacity.mandatory <= fictionet_engine_http3.VARINT_MAX)) &&
        (cfg.capacity.upper <= fictionet_engine_http3.VARINT_MAX)) &&
        (cfg.capacity.lower_items <= fictionet_engine_http3.VARINT_MAX)) &&
        (cfg.capacity.upper_items <= fictionet_engine_http3.VARINT_MAX)) &&
        (cfg.settings_count <= fictionet_engine_http3.VARINT_MAX)) &&
        (cfg.field_max <= fictionet_engine_http3.VARINT_MAX)) &&
        (cfg.max_bidirectional <= fictionet_engine_http3.VARINT_MAX)) &&
        (cfg.max_unidirectional <= fictionet_engine_http3.VARINT_MAX)) &&
        (cfg.maximum_local_streams <= fictionet_engine_http3.VARINT_MAX)) &&
        (cfg.table_capacity_bytes <= fictionet_engine_http3.VARINT_MAX)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, u64_le, hv]; omega
    simp only [hcond, ↓reduceIte]
    obtain ⟨i, hi, hiv⟩ := u64_add cfg.settings_count 9#u64 (by simp; omega)
    obtain ⟨i1, hi1, hi1v⟩ := u64_add cfg.field_max 2#u64 (by simp; omega)
    obtain ⟨i2, hi2, hi2v⟩ := u64_add cfg.max_bidirectional cfg.max_unidirectional (by omega)
    obtain ⟨i3, hi3, hi3v⟩ := u64_add i2 cfg.maximum_local_streams (by omega)
    obtain ⟨r, hr, hrv⟩ := u64_add i3 3#u64 (by simp; omega)
    obtain ⟨i4, hi4, hi4v⟩ := u64_add cfg.capacity.lower_items cfg.capacity.mandatory (by omega)
    have n9 : (9#u64 : U64).val = 9 := rfl
    have n2 : (2#u64 : U64).val = 2 := rfl
    have n3 : (3#u64 : U64).val = 3 := rfl
    rw [n9] at hiv; rw [n2] at hi1v; rw [n3] at hrv
    simp only [hi, hi1, hi2, hi3, hr, hi4, bind_ok, lift]
    refine ⟨_, rfl, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, u64_le, usize_to_u64, hiv, hi1v, hrv, hi3v, hi2v,
      hi4v, n2]
    have hf : (Http3Engine.settingsValues c.localSettings).fields.getD 0 = cfg.field_max.val := hc.fieldMax
    have n1 : (1#u64 : U64).val = 1 := rfl
    simp only [Output.Floor, Output.startupCharge, Output.receiveCharge, Output.receiveItems,
      Output.openCharge, capacity, hc.settings, hf, n1]
    constructor
    · rintro ⟨⟨⟨⟨⟨m, u⟩, ui⟩, lo⟩, li⟩, ⟨⟨l, up⟩, rw⟩, pu⟩
      refine ⟨⟨h5, h6, h7, h8, h9⟩, ⟨by omega, by omega, ui, lo, li⟩,
        ⟨by omega, pu, l, up, h1, h2, h3, h1i, h3i, h4⟩⟩
    · rintro ⟨_, ⟨m, u, ui, lo, li⟩, f⟩
      refine ⟨⟨⟨⟨⟨by omega, by omega⟩, ui⟩, lo⟩, li⟩, ⟨⟨f.lower, f.upper⟩, by have := f.rows; omega⟩, f.pushes⟩
  · have hcond : (((((((((((cfg.capacity.lower <= fictionet_engine_http3.VARINT_MAX) &&
        (cfg.capacity.mandatory <= fictionet_engine_http3.VARINT_MAX)) &&
        (cfg.capacity.upper <= fictionet_engine_http3.VARINT_MAX)) &&
        (cfg.capacity.lower_items <= fictionet_engine_http3.VARINT_MAX)) &&
        (cfg.capacity.upper_items <= fictionet_engine_http3.VARINT_MAX)) &&
        (cfg.settings_count <= fictionet_engine_http3.VARINT_MAX)) &&
        (cfg.field_max <= fictionet_engine_http3.VARINT_MAX)) &&
        (cfg.max_bidirectional <= fictionet_engine_http3.VARINT_MAX)) &&
        (cfg.max_unidirectional <= fictionet_engine_http3.VARINT_MAX)) &&
        (cfg.maximum_local_streams <= fictionet_engine_http3.VARINT_MAX)) &&
        (cfg.table_capacity_bytes <= fictionet_engine_http3.VARINT_MAX)) = false := by
      rw [Bool.eq_false_iff]; intro e
      simp only [Bool.and_eq_true, decide_eq_true_eq, u64_le, hv] at e
      exact hs (by omega)
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨sm, _, f⟩
    exact hs ⟨f.capacityLower, f.capacityMandatory, f.capacityUpper, f.lowerItems, f.upperItems, f.settings,
      sm.fieldMax, sm.maxBidirectional, sm.maxUnidirectional, sm.localStreams, sm.tableCapacity⟩

/-- What `new` decided, on both sides: an engine related to `initial`, with
its configuration's capacity at the floor and its scalars valid, or none
because one of those checks fails. -/
def Started {ROWS LOWER UPPER : Usize} (cfg : fictionet_engine_http3.Config) (c : Http3Engine.Config)
    (n : Http3Engine.Negotiated) : Option (Engine ROWS LOWER UPPER) → Prop
  | some s => s.config = cfg ∧ Rel c s (Http3Engine.initial c n) ∧ Output.Floor c (capacity cfg) ∧
      ScalarValid c
  | none => ¬ (ScalarValid c ∧ Small cfg ∧ Output.Floor c (capacity cfg) ∧ Fits ROWS LOWER UPPER cfg)

/-- The Rust setup is the negotiated facts. -/
def SetupRel (setup : fictionet_engine_http3.Setup) (n : Http3Engine.Negotiated) : Prop :=
  n.earlyAttempted = setup.early_attempted ∧ n.earlyAccepted = setup.early_accepted ∧
    n.remembered.getD {} = settings setup.remembered

/-- The remembered SETTINGS are variable-length integers (`NegotiatedValid`). -/
def RememberedValid (n : Http3Engine.Negotiated) : Prop :=
  ∀ old, n.remembered = some old → Http3Engine.VarInt old.table ∧ Http3Engine.VarInt old.blocked ∧
    ∀ limit, old.fields = some limit → Http3Engine.VarInt limit

theorem varint_u64 {x : Nat} (h : Http3Engine.VarInt x) : x < 2 ^ 64 := by
  unfold Http3Engine.VarInt at h
  have : Http3Spec.varintMax < 2 ^ 64 := by simp [Http3Spec.varintMax, Wire.Varint.max]
  omega

/-- Every valid negotiation has a Rust setup. -/
theorem setup_exists (n : Http3Engine.Negotiated) (hn : RememberedValid n) :
    ∃ setup, SetupRel setup n := by
  cases hr : n.remembered with
  | none =>
    exact ⟨⟨n.earlyAttempted, n.earlyAccepted, ⟨none, 0#u64, 0#u64⟩⟩, rfl, rfl, by simp [hr, settings]⟩
  | some old =>
    obtain ⟨ht, hb, hf⟩ := hn old hr
    have fields : ∃ f : Option U64, f.map (·.val) = old.fields := by
      cases hfo : old.fields with
      | none => exact ⟨none, rfl⟩
      | some l => exact ⟨some (UScalar.ofNatCore l (varint_u64 (hf l hfo))), by simp⟩
    obtain ⟨f, hfv⟩ := fields
    refine ⟨⟨n.earlyAttempted, n.earlyAccepted,
      ⟨f, UScalar.ofNatCore old.table (varint_u64 ht), UScalar.ofNatCore old.blocked (varint_u64 hb)⟩⟩,
      rfl, rfl, ?_⟩
    simp [hr, settings, hfv]

/-- No SETTINGS remembered: the defaults. -/
def noRemembered : fictionet_engine_http3.PeerSettings := ⟨none, 0#u64, 0#u64⟩

/-- A setup with no early data and nothing remembered. -/
def noSetup : fictionet_engine_http3.Setup := ⟨false, false, noRemembered⟩

theorem examples_remembered :
    Http3Engine.Examples.negotiated.remembered.getD {} = settings noSetup.remembered := by
  simp [settings, noSetup, noRemembered, Http3Engine.Examples.negotiated]

/-- `new` against the spec's `initial`. The setup's early-data facts and
remembered SETTINGS are the negotiated ones. -/
theorem new_starts {ROWS LOWER UPPER : Usize} {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config}
    (hc : ConfigRel cfg c) (n : Http3Engine.Negotiated) (setup : fictionet_engine_http3.Setup)
    (attempted : n.earlyAttempted = setup.early_attempted) (accepted : n.earlyAccepted = setup.early_accepted)
    (remembered : n.remembered.getD {} = settings setup.remembered) :
    ∃ o, Http3.new ROWS LOWER UPPER cfg setup = ok o ∧ Started cfg c n o := by
  unfold Http3.new
  obtain ⟨b, hb, hbi⟩ := config_ok_spec hc ROWS LOWER UPPER
  rw [hb, bind_ok]
  cases b
  · refine ⟨none, by simp, fun ⟨v, _⟩ => by simpa using hbi.mpr v⟩
  obtain ⟨b1, hb1, hb1i⟩ := fits_spec hc ROWS LOWER UPPER
  simp only [↓reduceIte, hb1, bind_ok]
  cases b1
  · refine ⟨none, by simp, fun ⟨_, sm, fl, f⟩ => by simpa using hb1i.mpr ⟨sm, fl, f⟩⟩
  obtain ⟨sm, fl, f⟩ := hb1i.mp rfl
  obtain ⟨r, hr, hrh⟩ := Http3Rows.new_spec ROWS fictionet_engine_http3.Row.Insts.CoreMarkerCopy
    { kind := .Ignored, «local» := false, receiving_open := false, sending_open := false,
      settings_seen := false, peer_asked_rejected := false, receiving_abandoned := false,
      cancellation_notified := false, decoding_abandoned := false, pending := .Empty,
      sending := .Initial }
  obtain ⟨d, hd, hdh⟩ := DequeProofs.new_spec fictionet_engine_http3.Lower LOWER
  obtain ⟨d1, hd1, hd1h⟩ := DequeProofs.new_spec fictionet_engine_http3.Upper UPPER
  obtain ⟨d2, hd2, hd2h⟩ := DequeProofs.new_spec U64 LOWER
  obtain ⟨r1, hr1, hr1h⟩ := Http3Rows.new_spec ROWS fictionet_engine_http3.Push.Insts.CoreMarkerCopy
    { cancelled := false, first_seen := 0#u64 }
  simp only [↓reduceIte, client_spec, hr, hd, hd1, hd2, hr1, bind_ok]
  have hif : ∀ (p : Bool) (x y : fictionet_engine_http3.PeerSettings),
      (if p = true then ok x else ok y : Result fictionet_engine_http3.PeerSettings) = ok (if p = true then x else y) := by
    intro p x y; cases p <;> rfl
  rw [hif, bind_ok]
  refine ⟨_, rfl, rfl, ?_, fl, hbi.mp rfl⟩
  have hrole := hc.role
  exact {
    config := hc
    fits := f
    small := sm
    floor := fl
    closed := rfl
    restart := rfl
    early := by
      simp only [Http3Engine.initial, hrole, attempted, accepted]
      cases cfg.role <;> simp [Http3EngineRefines.role]
    earlyAttempted := attempted
    earlyAccepted := accepted
    now := rfl
    lastActivity := rfl
    epoch := rfl
    opening := rfl
    applicationBidi := rfl
    applicationUni := rfl
    availableBidi := rfl
    availableUni := rfl
    ticket := rfl
    ticketFloor := by simp [Http3Engine.initial]
    localControl := rfl
    localEncoder := rfl
    localDecoder := rfl
    peerControl := rfl
    peerEncoder := rfl
    peerDecoder := rfl
    originUsable := rfl
    unknownBytes := rfl
    peerSettings := by
      simp only [Http3Engine.initial, hrole, attempted]
      cases cfg.role <;> cases setup.early_attempted <;>
        simp [Http3EngineRefines.role, settings, remembered]
    remembered := remembered
    settingsReceived := rfl
    peerGoaway := rfl
    peerMaximumPush := rfl
    sentGoaway := rfl
    lowerHeld := ⟨[], hdh, rfl⟩
    application := by simp [Http3Engine.initial, Output.applicationCharge, Admission.charge]
    applicationItems := by simp [Http3Engine.initial, Output.applicationItems]
    mandatory := by
      simp [Http3Engine.initial, Output.mandatoryCharge, Admission.charge, Output.deferred]
    feedbackHeld := ⟨[], hd2h, rfl⟩
    upperHeld := ⟨[], hd1h, rfl⟩
    upperCharge := by simp [Http3Engine.initial]
    upperItems := by simp [Http3Engine.initial]
    rowsHeld := ⟨[], hrh, by simp, rfl, fun id => by simp [Http3Engine.initial, lookup]⟩
    peerBidi := by simp [Http3Engine.initial, Http3Engine.peerRowCount]
    peerUni := by simp [Http3Engine.initial, Http3Engine.peerRowCount]
    localRows := by simp [Http3Engine.initial, Http3Engine.localRowSlots]
    sentMaximumPush := rfl
    pushesHeld := ⟨[], hr1h, by simp, rfl, fun id => by simp [Http3Engine.initial, lookupPush]⟩
    pushPermissions := by simp [Http3Engine.initial, Http3Engine.grantedPushes]
    pushGrant := by simp [Http3Engine.initial, Http3Engine.grantedPushes]
    pushRecords := fun _ _ hs => by simp [Http3Engine.initial] at hs
    unfilled := {
      goawayFloor := rfl
      deferred := rfl
      qpack := rfl
      pushCount := rfl }
    barriers := fun _ out hout => by simp [Http3Engine.initial] at hout
    restartClient := fun hr => by simp [Http3Engine.initial] at hr
    openingTicket := fun _ ho => by simp [Http3Engine.initial] at ho
    pendingTicket := fun _ ho => by simp [Http3Engine.initial] at ho
    clientRequests := fun _ _ hs => by simp [Http3Engine.initial] at hs
    requestsOpen := fun _ _ hs => by simp [Http3Engine.initial] at hs
    peerBound := by simp [Http3Engine.initial, Http3Engine.peerRowCount]
    localCritical := fun _ _ hs => by simp [Http3Engine.initial] at hs
    insertCount := rfl
    decoderCapacity := rfl
    encoderCapacity := rfl
    insertBound := insertBound_zero (by rw [hc.table]; exact sm.tableCapacity)
    pendingRows := fun _ _ hs => by simp [Http3Engine.initial] at hs
    pendingValid := fun _ _ hs => by simp [Http3Engine.initial] at hs
    bounded := by
      simp [Output.Bounded, Http3Engine.initial, Output.applicationCharge, Output.mandatoryCharge, Output.applicationItems,
        Admission.charge, Output.deferred, Http3Engine.outstandingStorage] }

end Http3EngineRefines
