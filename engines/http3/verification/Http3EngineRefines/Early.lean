import Http3EngineRefines.OpenFailed

/-! # Early data

Both sides of `prepare_live` for `earlyOutcome` (the client learns whether
its early data was accepted) and `earlyRestarted` (after a rejection the
provider's barrier completed, and the connection starts over in the next
epoch). RFC 9001 section 4.6.2, RFC 9114 section 7.2.4.2, RFC 9204 section
3.2.3. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

theorem u64_succ (x : U64) (hx : ¬ x = core.num.U64.MAX) : x.val + 1 < 2 ^ 64 := by
  have := x.hmax
  have hne : x.val ≠ 2 ^ 64 - 1 := by
    intro e; apply hx; apply UScalar.eq_of_val_eq; rw [e, max_val]
  scalar_tac

theorem live_early (h : Rel c s a) (closed : a.closed = false) (epoch : U64) (accepted : Bool)
    (ready : Http3Engine.InputReady c a (.earlyOutcome epoch.val accepted)) :
    ∃ o, Http3.prepare_live s (.EarlyOutcome epoch accepted) = ok o ∧
      Prepared c s a (.earlyOutcome epoch.val accepted) o := by
  have hrp : a.restartPending = none := by
    unfold Http3Engine.InputReady at ready
    cases hr : a.restartPending with
    | none => rfl
    | some _ => rw [hr] at ready; exact ready.elim
  simp only [Http3.prepare_live, Http3.prepare_early, client_spec, bind_ok]
  by_cases hgo : role s.config.role = Http3Spec.Role.client ∧ s.early_pending = true ∧ epoch = s.epoch
  · obtain ⟨hcl, hep, heq⟩ := hgo
    have hcond : (decide (role s.config.role = Http3Spec.Role.client) && s.early_pending &&
        decide (epoch = s.epoch)) = true := by simp [hcl, hep, heq]
    simp only [hcond, ↓reduceIte]
    have pending : c.role = .client ∧ a.earlyPending = true :=
      ⟨by rw [h.config.role]; exact hcl, by rw [h.early]; exact hep⟩
    have current : epoch.val = a.epoch := by rw [h.epoch, heq]
    have cstep := Http3Engine.CoreStep.earlyOutcome (c := c) a epoch.val accepted pending current
    cases accepted with
    | true =>
      simp only [↓reduceIte]
      simp only [Http3Engine.earlyOutcome, ↓reduceIte] at cstep
      exact ⟨_, rfl, some_of h closed ready cstep (Or.inl closed) (charge_same h.toCore rfl rfl rfl rfl)
        fun _ => ⟨{ s with early_pending := false, early_accepted := true }, rfl, rfl,
          { h.toCore with early := rfl, earlyAccepted := rfl, unfilled := by unfilled_of h.unfilled }⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨fn, m, hfn, hm, hmv⟩ := one_plus_feedback h
      simp only [hfn, lift, hm, bind_ok]
      have hmd : ∀ b : Http3Engine.Connection, b.deferredControl = a.deferredControl →
          b.qpack = a.qpack → m.val = Output.mandatoryCharge [Http3Engine.Lower.shutdown .localExhaustion] +
            Output.deferred b := fun b h1 h2 => by
        rw [hmv, deferred_eq h1 h2]; have : Output.mandatoryCharge [Http3Engine.Lower.shutdown .localExhaustion] = 1 := rfl
        omega
      have hmd' : ∀ b : Http3Engine.Connection, b.deferredControl = a.deferredControl →
          b.qpack = a.qpack → m.val = Output.mandatoryCharge [Http3Engine.Lower.discardEarly a.epoch (a.epoch + 1)] +
            Output.deferred b := fun b h1 h2 => by
        rw [hmv, deferred_eq h1 h2]; have : Output.mandatoryCharge [Http3Engine.Lower.discardEarly a.epoch (a.epoch + 1)] = 1 := rfl
        omega
      have h1 : Core c { s with closed := true, early_pending := false }
          { a with closed := true, earlyPending := false } :=
        { h.toCore with closed := rfl, early := rfl, unfilled := by unfilled_of h.unfilled }
      by_cases hmax : s.epoch = core.num.U64.MAX
      · have hev : Http3Stream.counterBound ≤ a.epoch + 1 := by
          rw [h.epoch, hmax, max_val]; simp [Http3Stream.counterBound]
        simp only [Http3Engine.earlyOutcome, Bool.false_eq_true, ↓reduceIte, hev] at cstep
        have hu := h.upperCharge
        have hlt := (bounded_lt h).2.2
        obtain ⟨n, hn, hnv⟩ := u64_add s.charge.upper 1#u64 (by simp; omega)
        have hlti := (items_lt h).2
        obtain ⟨n', hn', hnv'⟩ := u64_add s.charge.upper_items 1#u64 (by simp; omega)
        refine ⟨some (.EarlyExhausted,
            { application := 0#u64, application_items := 0#u64, mandatory := m, upper := n, upper_items := n' }),
          by simp [hmax, hn, hn'], some_of h closed ready cstep (Or.inr rfl)
            ⟨by simp [Output.applicationCharge, Admission.charge, Output.Mandatory],
             hmd _ rfl rfl,
             by simp [hnv, h.upperCharge, List.map_append], quiet_of h.toCore rfl rfl,
             by simp [Output.applicationItems, Output.Mandatory],
             by simp [hnv', h.upperItems]⟩ fun b => ?_⟩
        obtain ⟨s1, hs1, hc1, hr1⟩ := clear_lower_core h1
        obtain ⟨s2, hs2, hc2, hr2⟩ := command_core hr1 (.Shutdown .LocalExhaustion)
          (by rw [hc1]; exact ⟨b.1, b.2.1, b.2.2.2.2.1⟩) (fun _ => rfl)
        obtain ⟨s3, hs3, hc3, hr3⟩ := notify_core hr2 (.Closed .LocalExhaustion)
          (by rw [hc2, hc1]; exact ⟨by simpa [Http3Engine.emit, upper, cause] using b.2.2.1, by simpa [Http3Engine.emit] using b.2.2.2.2.2⟩)
        refine ⟨s3, ?_, by rw [hc3, hc2, hc1], ?_⟩
        · simp only [Http3.commit]
          rw [hs1, bind_ok, hs2, bind_ok]
          exact hs3
        · convert hr3 using 1
          simp [Http3Engine.emit, Http3Engine.acceptedFloor, Http3Engine.acceptedIdentifier, lower, upper, cause]
          rfl
      · have hsucc := u64_succ s.epoch hmax
        obtain ⟨n, hn, hnv⟩ := u64_add s.epoch 1#u64 (by simpa using hsucc)
        have hnv' : n.val = a.epoch + 1 := by rw [hnv, h.epoch]; rfl
        have hnot : ¬ Http3Stream.counterBound ≤ a.epoch + 1 := by
          rw [← hnv']; have := n.hmax; simp [Http3Stream.counterBound]; scalar_tac
        simp only [Http3Engine.earlyOutcome, Bool.false_eq_true, ↓reduceIte, hnot] at cstep
        refine ⟨some (.EarlyRejected, { s.charge with application := 0#u64, application_items := 0#u64, mandatory := m }),
          by simp [hmax], some_of h closed ready cstep (Or.inl closed)
            ⟨by simp [Output.applicationCharge, Admission.charge, Output.Mandatory],
             hmd' _ rfl rfl,
             h.upperCharge, quiet_of h.toCore rfl rfl,
             by simp [Output.applicationItems, Output.Mandatory], h.upperItems⟩ fun b => ?_⟩
        have h2 : Core c { s with restart_pending := some n, early_pending := false }
            { a with earlyPending := false, restartPending := some (a.epoch + 1) } :=
          { h.toCore with
            restart := by simp [hnv']
            early := rfl
            unfilled := by unfilled_of h.unfilled
            barriers := fun hr => by simp at hr
            restartClient := fun _ => pending.1 }
        obtain ⟨s1, hs1, hc1, hr1⟩ := clear_lower_core h2
        obtain ⟨s2, hs2, hc2, hr2⟩ := command_core hr1 (.DiscardEarly s.epoch n)
          (by rw [hc1]; exact ⟨b.1, b.2.1, b.2.2.2.2.1⟩) (fun hr => by simp at hr)
        refine ⟨s2, ?_, by rw [hc2, hc1], ?_⟩
        · simp only [Http3.commit, hn, bind_ok]
          rw [hs1, bind_ok]
          have he : s1.epoch = s.epoch := by
            obtain ⟨d, hd, _⟩ := DequeProofs.clear_spec s.lower
            simp only [Http3.clear_lower, hd, hfn, lift, bind_ok, ok.injEq] at hs1
            rw [← hs1]
          rw [he]
          exact hs2
        · convert hr2 using 1
          simp [Http3Engine.emit, Http3Engine.acceptedFloor, lower, h.epoch, hnv']
  · have hcond : (decide (role s.config.role = Http3Spec.Role.client) && s.early_pending &&
        decide (epoch = s.epoch)) = false := by
      rw [Bool.eq_false_iff]; intro hc; apply hgo; simpa using hc
    refine ⟨none, by simp [hcond], none_of (fun a' hc => ?_) (by simp) (by simp)⟩
    cases hc with
    | earlyOutcome _ _ pending current =>
      apply hgo
      refine ⟨by rw [← h.config.role]; exact pending.1, by rw [← h.early]; exact pending.2, ?_⟩
      rw [u64_eq, ← h.epoch]; exact current

/-- `earlyRestarted`: everything the engine keeps starts over. The rows
were a client's, so none was a request and no cancellation is reported. -/
theorem restart_core (h : Core c s a) (hcl : s.closed = false) (client : c.role = .client)
    (nw : U64) :
    ∃ s', Http3.restart s nw = ok s' ∧ s'.config = s.config ∧
      s'.charge = { s.charge with application := 0#u64, application_items := 0#u64, mandatory := 0#u64 } ∧
      Core c s' (Http3Engine.earlyRestarted c a nw.val) := by
  obtain ⟨rs, hrs, _, _, _⟩ := h.rowsHeld
  obtain ⟨r1, hr1, hh1⟩ := Http3Rows.clear_spec fictionet_engine_http3.Row.Insts.CoreMarkerCopy s.rows rs hrs
  obtain ⟨ps, hps, _, _, _⟩ := h.pushesHeld
  obtain ⟨p1, hp1, hph1⟩ := Http3Rows.clear_spec fictionet_engine_http3.Push.Insts.CoreMarkerCopy s.pushes ps hps
  obtain ⟨f1, hf1, hfh⟩ := DequeProofs.clear_spec s.feedback
  obtain ⟨d, hd, hdh⟩ := DequeProofs.clear_spec s.lower
  obtain ⟨n, hn, hnv⟩ := DequeProofs.len_spec f1 [] hfh
  have hz : UScalar.cast .U64 n = 0#u64 := UScalar.eq_of_val_eq (by rw [cast_u64_val, hnv]; rfl)
  have hup : (Http3Engine.earlyRestarted c a nw.val).upper = a.upper := by
    unfold Http3Engine.earlyRestarted
    dsimp only
    conv => rhs; rw [← List.append_nil a.upper]
    congr 1
    rw [List.filterMap_eq_nil_iff]
    intro id _
    cases hs : a.streams id with
    | none => rfl
    | some r =>
      have hnr : r.kind ≠ .request := by
        intro hk
        have := h.clientRequests id r hs hk
        rw [client] at this; cases this
      simp [hnr]
  refine ⟨{ s with
      restart_pending := none, early_pending := false, rows := r1, feedback := f1, epoch := nw
      early_attempted := false, early_accepted := false, lower := d
      charge := { s.charge with application := 0#u64, application_items := 0#u64, mandatory := 0#u64 }
      peer_bidi := 0#u64, peer_uni := 0#u64, unknown_bytes := 0#u64
      opening := none, application_bidi := none, application_uni := none
      available_bidi := none, available_uni := none, next_ticket := 3#u64, tickets_spent := false
      local_control := none, local_encoder := none, local_decoder := none
      peer_control := none, peer_encoder := none, peer_decoder := none
      peer_settings := ⟨none, 0#u64, 0#u64⟩, settings_received := false, peer_goaway := none
      peer_maximum_push := none, sent_goaway := none, sent_maximum_push := none, pushes := p1,
      insert_count := 0#u64, decoder_capacity := 0#u64, encoder_capacity := 0#u64 },
      ?_, rfl, rfl, ?_⟩
  · simp only [Http3.restart, hr1, hf1, bind_ok, Http3.clear_lower, hd, hn, lift, hz, hp1]
  obtain ⟨ys, hys, hya⟩ := h.upperHeld
  exact {
    config := h.config
    fits := h.fits
    small := h.small
    floor := h.floor
    closed := hcl.symm ▸ rfl
    restart := rfl
    early := by simp [Http3Engine.earlyRestarted, Http3Engine.initial]
    earlyAttempted := rfl
    earlyAccepted := rfl
    now := h.now
    lastActivity := h.lastActivity
    epoch := rfl
    opening := rfl
    applicationBidi := rfl
    applicationUni := rfl
    availableBidi := rfl
    availableUni := rfl
    ticket := by simp [Http3Engine.earlyRestarted, Http3Engine.initial]
    ticketFloor := by simp [Http3Engine.earlyRestarted, Http3Engine.initial]
    localControl := rfl
    localEncoder := rfl
    localDecoder := rfl
    peerControl := rfl
    peerEncoder := rfl
    peerDecoder := rfl
    originUsable := h.originUsable
    unknownBytes := rfl
    peerSettings := by simp [Http3Engine.earlyRestarted, Http3Engine.initial, settings]
    remembered := h.remembered
    settingsReceived := rfl
    peerGoaway := rfl
    peerMaximumPush := rfl
    sentGoaway := rfl
    sentMaximumPush := rfl
    pushesHeld := ⟨[], hph1, by simp, rfl, fun id => rfl⟩
    lowerHeld := ⟨[], hdh, rfl⟩
    application := rfl
    applicationItems := rfl
    mandatory := by
      simp [Output.deferred, Output.mandatoryCharge, Admission.charge, Http3Engine.earlyRestarted,
        Http3Engine.initial]
    feedbackHeld := ⟨[], hfh, by simp [Http3Engine.earlyRestarted, Http3Engine.initial]⟩
    upperHeld := ⟨ys, hys, by rw [hup, hya]⟩
    upperCharge := by rw [hup]; exact h.upperCharge
    upperItems := by rw [hup]; exact h.upperItems
    rowsHeld := ⟨[], hh1, by simp, rfl, fun id => rfl⟩
    peerBidi := rfl
    peerUni := rfl
    localRows := rfl
    unfilled := {
      goawayFloor := h.unfilled.goawayFloor
      deferred := rfl
      qpack := rfl
      pushCount := rfl }
    pushPermissions := by simp [Http3Engine.earlyRestarted, Http3Engine.initial, Http3Engine.grantedPushes]
    pushGrant := by simp [Http3Engine.earlyRestarted, Http3Engine.initial, Http3Engine.grantedPushes]
    pushRecords := fun _ _ hs => by simp [Http3Engine.earlyRestarted, Http3Engine.initial] at hs
    barriers := fun _ out hout => by simp [Http3Engine.earlyRestarted, Http3Engine.initial] at hout
    restartClient := fun _ => client
    openingTicket := fun _ hr => by simp [Http3Engine.earlyRestarted, Http3Engine.initial] at hr
    pendingTicket := fun _ hr => by simp [Http3Engine.earlyRestarted, Http3Engine.initial] at hr
    clientRequests := fun _ _ hs => by simp [Http3Engine.earlyRestarted, Http3Engine.initial] at hs
    requestsOpen := fun _ _ hs => by simp [Http3Engine.earlyRestarted, Http3Engine.initial] at hs
    localCritical := fun _ _ hs => by simp [Http3Engine.earlyRestarted, Http3Engine.initial] at hs
    peerBound := by simp [Http3Engine.earlyRestarted, Http3Engine.initial, Http3Engine.peerRowCount]
    insertCount := rfl
    decoderCapacity := rfl
    encoderCapacity := rfl
    insertBound := insertBound_zero (by rw [h.config.table]; exact h.small.tableCapacity)
    pendingRows := fun _ _ hs => by simp [Http3Engine.earlyRestarted, Http3Engine.initial] at hs
    pendingValid := fun _ _ hs => by simp [Http3Engine.earlyRestarted, Http3Engine.initial] at hs }

theorem live_restarted (h : Rel c s a) (closed : a.closed = false) (old new : U64)
    (ready : Http3Engine.InputReady c a (.earlyRestarted old.val new.val)) :
    ∃ o, Http3.prepare_live s (.EarlyRestarted old new) = ok o ∧
      Prepared c s a (.earlyRestarted old.val new.val) o := by
  simp only [Http3.prepare_live, Http3.prepare_restarted]
  by_cases hmax : old = core.num.U64.MAX
  · refine ⟨none, by simp [hmax], none_of (fun a' hc => ?_) (by simp) (by simp)⟩
    cases hc with
    | earlyRestarted _ _ _ _ fresh _ =>
      have := u64_val_lt new
      rw [hmax, max_val] at fresh
      omega
  have hsucc := u64_succ old hmax
  obtain ⟨n, hn, hnv⟩ := u64_add old 1#u64 (by simpa using hsucc)
  have hnv' : n.val = old.val + 1 := by rw [hnv]; rfl
  simp only [hmax, ↓reduceIte, holds_stream_spec, hn, bind_ok]
  obtain ⟨xs, hxs, hxa⟩ := h.lowerHeld
  have hdis : Http3.discard_taken s old new = ok (xs.all fun x => !namesSpec c x (.DiscardEarly old new)) :=
    unqueued_spec c s.lower xs hxs _
  have no : ∀ a', Http3Engine.CoreStep c a (.earlyRestarted old.val new.val) a' →
      old = s.epoch ∧ s.restart_pending.map (·.val) = some new.val ∧ new = n ∧
      (xs.all fun x => !namesSpec c x (.DiscardEarly old new)) = true := by
    intro a' hc
    cases hc with
    | earlyRestarted _ _ current pending fresh dispatched =>
      refine ⟨by rw [u64_eq, ← h.epoch]; exact current, by rw [← h.restart]; exact pending,
        by rw [u64_eq, hnv']; exact fresh.1, ?_⟩
      rw [discard_not_queued]; rw [hxa] at dispatched; exact dispatched
  by_cases hgo : old = s.epoch ∧ s.restart_pending.map (·.val) = some new.val ∧ new = n ∧
      (xs.all fun x => !namesSpec c x (.DiscardEarly old new)) = true
  · obtain ⟨hold, hpend, hnew, hd⟩ := hgo
    have hcond : (decide (old = s.epoch) && decide (s.restart_pending.map (·.val) = some new.val) &&
        decide (new = n)) = true := by simp [hold, hpend, hnew]
    simp only [hcond, ↓reduceIte, hdis, hd, bind_ok]
    have current : old.val = a.epoch := by rw [h.epoch, hold]
    have pending : a.restartPending = some new.val := by rw [h.restart]; exact hpend
    have fresh : new.val = old.val + 1 ∧ new.val < Http3Stream.counterBound :=
      ⟨by rw [hnew, hnv'], by have := u64_val_lt new; simp [Http3Stream.counterBound]; omega⟩
    have dispatched : Http3Engine.Lower.discardEarly old.val new.val ∉ a.lower := by
      rw [hxa]; exact (discard_not_queued c xs old new).mp hd
    have cstep := Http3Engine.CoreStep.earlyRestarted (c := c) a old.val new.val current pending fresh
      dispatched
    have client := h.restartClient (by rw [pending]; simp)
    have hcl : s.closed = false := by rw [← h.closed]; exact closed
    obtain ⟨s', hs', hc, hch, hr⟩ := restart_core h.toCore hcl client new
    refine ⟨_, rfl, some_of h closed ready cstep (Or.inl rfl) ?_ fun _ => ⟨s', hs', hc, hr⟩⟩
    rw [← hch]
    exact ⟨hr.application, hr.mandatory, hr.upperCharge, quiet_of hr rfl rfl, hr.applicationItems, hr.upperItems⟩
  · have hcond : (decide (old = s.epoch) && decide (s.restart_pending.map (·.val) = some new.val) &&
        decide (new = n)) = true → (xs.all fun x => !namesSpec c x (.DiscardEarly old new)) = false := by
      intro hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [Bool.eq_false_iff]; intro hd; exact hgo ⟨hc.1.1, hc.1.2, hc.2, hd⟩
    refine ⟨none, ?_, none_of (fun a' hc => hgo (no a' hc)) (by simp) (by simp)⟩
    by_cases hc : (decide (old = s.epoch) && decide (s.restart_pending.map (·.val) = some new.val) &&
        decide (new = n)) = true
    · simp only [hc, ↓reduceIte, hdis, hcond hc, bind_ok, Bool.false_eq_true]
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]

end Http3EngineRefines
