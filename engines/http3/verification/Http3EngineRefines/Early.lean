import Http3EngineRefines.RowSteps

/-! # Early data

The client learns whether its early data was accepted (`earlyOutcome`);
after a rejection the provider's barrier completes and the connection
starts over in the next epoch (`earlyRestarted`). RFC 9001 section 4.6.2,
RFC 9114 section 7.2.4.2, RFC 9204 section 3.2.3. -/

open Aeneas Aeneas.Std Result
open TableProofs (Distinct keyOf)
open fictionet_engine_http3 (Http3)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-- `CoreStep.earlyOutcome`. -/
theorem early_outcome_took (h : Rel c s a) (room : a.upper.length < UPPER.val)
    (roomL : 1 ≤ LOWER.val) (epoch : U64) (accepted : Bool) :
    ∃ b s', Http3.early_outcome s epoch accepted = ok (b, s') ∧
      Took c s a (.earlyOutcome epoch.val accepted) b s' := by
  unfold Http3.early_outcome
  simp only [client_spec, bind_ok]
  by_cases hgo : role s.config.role = Http3Spec.Role.client ∧ s.early_pending = true ∧ epoch = s.epoch
  · obtain ⟨hcl, hep, heq⟩ := hgo
    have hcond : (decide (role s.config.role = Http3Spec.Role.client) && s.early_pending &&
        decide (epoch = s.epoch)) = true := by simp [hcl, hep, heq]
    simp only [hcond, ↓reduceIte]
    have pending : c.role = .client ∧ a.earlyPending = true := ⟨by rw [h.config.role]; exact hcl,
      by rw [h.early]; exact hep⟩
    have current : epoch.val = a.epoch := by rw [h.epoch, heq]
    cases accepted with
    | true =>
      refine ⟨true, { s with early_pending := false }, rfl, took_step (.earlyOutcome a epoch.val true pending current) ?_⟩
      exact { h with early := rfl }
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨d, hd, hdh⟩ := Http3DequeProofs.clear_spec s.lower
      by_cases hmax : s.epoch = core.num.U64.MAX
      · have hev : a.epoch + 1 = Http3Stream.counterBound := by
          rw [h.epoch, hmax, max_val]; rfl
        have h0 : Rel c { s with closed := true, early_pending := false, lower := d }
            { a with closed := true, earlyPending := false, lower := [] } :=
          { h with
            closed := rfl
            early := rfl
            lowerHeld := ⟨[], hdh, rfl⟩
            barriers := fun _ out hout => by simp at hout }
        obtain ⟨d2, hd2, h2⟩ := command_rel h0 (by simp; omega) (.Shutdown .LocalExhaustion) rfl
        obtain ⟨q, hq, h3⟩ := notify_rel h2 (by simpa [Http3Engine.emit] using room) (.Closed .LocalExhaustion)
        refine ⟨true, _, by simp only [eq_true hmax, ↓reduceIte, hd, bind_ok, hd2, hq]; rfl,
          took_step (.earlyOutcome a epoch.val false pending current) ?_⟩
        convert h3 using 1
        unfold Http3Engine.earlyOutcome
        simp only [Bool.false_eq_true, ↓reduceIte, hev, le_refl]
        simp [Http3Engine.emit, lower, upper, cause]
        rfl
      · have hlt : s.epoch.val + 1 < 2 ^ 64 := by
          have := s.epoch.hmax
          have hne : s.epoch.val ≠ 2 ^ 64 - 1 := by
            intro e; apply hmax; apply UScalar.eq_of_val_eq; rw [e, max_val]
          scalar_tac
        obtain ⟨n, hn, hnv⟩ := u64_add s.epoch 1#u64 (by simpa using hlt)
        obtain ⟨r, d2, hpush, hcase⟩ := Http3DequeProofs.push_back_spec d [] hdh (.DiscardEarly s.epoch n)
        rcases hcase with ⟨_, _, hd2⟩ | ⟨hfull, _⟩
        · have hnv' : n.val = a.epoch + 1 := by rw [hnv, h.epoch]; rfl
          refine ⟨true, { s with restart_pending := some n, early_pending := false, lower := d2 },
            by simp [hmax, hn, hd, Http3.command, hpush],
            took_step (.earlyOutcome a epoch.val false pending current) ?_⟩
          have hnot : ¬ Http3Stream.counterBound ≤ a.epoch + 1 := by
            rw [← hnv']; have := n.hmax; simp [Http3Stream.counterBound]; scalar_tac
          unfold Http3Engine.earlyOutcome
          simp only [Bool.false_eq_true, ↓reduceIte, hnot]
          exact { h with
            restart := by simp [hnv']
            early := rfl
            lowerHeld := ⟨[.DiscardEarly s.epoch n], hd2, by simp [lower, h.epoch, hnv']⟩
            barriers := fun hr => by simp at hr }
        · simp at hfull; omega
  · have hcond : (decide (role s.config.role = Http3Spec.Role.client) && s.early_pending &&
        decide (epoch = s.epoch)) = false := by
      rw [Bool.eq_false_iff]; intro hc; apply hgo; simpa using hc
    exact ⟨false, s, by simp [hcond], took_refused⟩

theorem filterMap_none {α β : Type} {l : List α} {f : α → Option β} (H : ∀ x ∈ l, f x = none) :
    l.filterMap f = [] := List.filterMap_eq_nil_iff.mpr H

theorem lookup_replicate (n id : Nat) : lookup (List.replicate n none) id = none := by
  unfold lookup
  have : (List.replicate n (none : Option (U64 × fictionet_engine_http3.Row))).findIdx?
      (TableProofs.hit (fun k => decide (k.val = id))) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro o ho
    rw [List.eq_of_mem_replicate ho]
    rfl
  rw [this]

theorem keysOf_replicate (n : Nat) : keysOf (List.replicate n none) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [keysOf, List.replicate_succ, keyOf]

theorem distinct_replicate (n : Nat) :
    Distinct (List.replicate n (none : Option (U64 × fictionet_engine_http3.Row))) := by
  intro i j hi hj k hk _
  simp [keyOf] at hk

/-- `CoreStep.earlyRestarted`: start over in the next epoch. A rejected
request would be reported here; this engine holds no request row at a
restart (it refuses one, and a client has none). -/
theorem early_restarted_took (h : Rel c s a) (hclosed : s.closed = false) (old new : U64) :
    ∃ b s', Http3.early_restarted s old new = ok (b, s') ∧
      Took c s a (.earlyRestarted old.val new.val) b s' := by
  unfold Http3.early_restarted
  by_cases hmax : old = core.num.U64.MAX
  · exact ⟨false, s, by simp [hmax], took_refused⟩
  · have hlt : old.val + 1 < 2 ^ 64 := by
      have := old.hmax
      have hne : old.val ≠ 2 ^ 64 - 1 := by
        intro e; apply hmax; apply UScalar.eq_of_val_eq; rw [e, max_val]
      scalar_tac
    obtain ⟨n, hn, hnv⟩ := u64_add old 1#u64 (by simpa using hlt)
    simp only [hmax, ↓reduceIte, holds_stream_spec, hn, bind_ok]
    by_cases hgo : old = s.epoch ∧ s.restart_pending.map (·.val) = some new.val ∧ new = n ∧
        s.messages = 0#u64
    · obtain ⟨hold, hpend, hnew, hz⟩ := hgo
      have hcond : (decide (old = s.epoch) && decide (s.restart_pending.map (·.val) = some new.val) &&
          decide (new = n) && decide (s.messages = 0#u64)) = true := by
        simp [hold, hpend, hnew, hz]
      simp only [hcond, ↓reduceIte]
      obtain ⟨xs, hxs, hxa, _⟩ := lower_length h
      have hdis := unqueued_spec c s.lower xs hxs (.DiscardEarly old new)
      simp only [Http3.discard_taken, hdis, bind_ok]
      by_cases hd : (xs.all fun x => !namesSpec c x (.DiscardEarly old new)) = true
      · simp only [hd, ↓reduceIte]
        obtain ⟨t, ht, htv⟩ := TableProofs.new_spec U64 fictionet_engine_http3.Row ROWS
        obtain ⟨d, hdq, hdh⟩ := Http3DequeProofs.clear_spec s.lower
        simp only [ht, hdq, bind_ok]
        have hz' : s.messages.val = 0 := by rw [hz]; rfl
        have current : old.val = a.epoch := by rw [h.epoch, hold]
        have pending : a.restartPending = some new.val := by rw [h.restart]; exact hpend
        have fresh : new.val = old.val + 1 ∧ new.val < Http3Stream.counterBound := by
          rw [hnew, hnv]
          exact ⟨rfl, by have := n.hmax; simp [Http3Stream.counterBound]; rw [hnv] at *; scalar_tac⟩
        have dispatched : Http3Engine.Lower.discardEarly old.val new.val ∉ a.lower := by
          rw [hxa]; exact (discard_not_queued c xs old new).mp hd
        refine ⟨true, _, rfl, took_step (.earlyRestarted a old.val new.val current pending fresh dispatched) ?_⟩
        unfold Http3Engine.earlyRestarted
        dsimp only
        rw [filterMap_none (l := a.streamIds) ?notes]
        case notes =>
          intro id _
          cases hs : a.streams id with
          | none => rfl
          | some r =>
            have := (no_request_iff h).mp hz' id r hs
            simp [this]
        obtain ⟨ys, hys, hya⟩ := h.upperHeld
        exact {
          config := h.config
          closed := hclosed.symm ▸ rfl
          restart := rfl
          early := by simp [Http3Engine.initial]
          now := h.now
          lastActivity := h.lastActivity
          epoch := rfl
          opening := rfl
          applicationBidi := rfl
          applicationUni := rfl
          availableBidi := rfl
          availableUni := rfl
          ticket := by simp [Http3Engine.initial]
          localControl := rfl
          localEncoder := rfl
          localDecoder := rfl
          peerControl := rfl
          peerEncoder := rfl
          peerDecoder := rfl
          originUsable := h.originUsable
          unknownBytes := rfl
          lowerHeld := ⟨[], hdh, rfl⟩
          upperHeld := ⟨ys, hys, by show a.upper ++ [] = ys.map upper; simp [hya]⟩
          distinct := by rw [htv]; exact distinct_replicate _
          streams := fun id => by rw [htv, lookup_replicate]; rfl
          streamIds := by rw [htv, keysOf_replicate]; exact List.Perm.refl _
          peerBidi := rfl
          peerUni := rfl
          messages := rfl
          pushIds := rfl
          pushes := fun _ => rfl
          sentGoaway := rfl
          peerGoaway := rfl
          deferred := rfl
          feedback := rfl
          reported := le_refl _
          barriers := fun _ out hout => by simp [Http3Engine.initial] at hout
          clientRequests := fun _ _ hs => by simp [Http3Engine.initial] at hs
          requestsOpen := fun _ _ hs => by simp [Http3Engine.initial] at hs }
      · have hd' : (xs.all fun x => !namesSpec c x (.DiscardEarly old new)) = false := by simpa using hd
        exact ⟨false, s, by simp only [hd', Bool.false_eq_true, ↓reduceIte], took_refused⟩
    · have hcond : (decide (old = s.epoch) && decide (s.restart_pending.map (·.val) = some new.val) &&
          decide (new = n) && decide (s.messages = 0#u64)) = false := by
        rw [Bool.eq_false_iff]; intro hc; apply hgo
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
      exact ⟨false, s, by simp only [hcond, Bool.false_eq_true, ↓reduceIte], took_refused⟩

end Http3EngineRefines
