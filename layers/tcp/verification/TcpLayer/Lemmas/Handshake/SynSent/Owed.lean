import TcpProtoSpec.ResetProgress

/-! # Phase 1 (`Handshake`), SYN-SENT arrival: nothing but resets is owed before the peer's SYN

Pure `rfc/tcp` facts about the replies a connection owes (`owedReplies`)
before it has processed the peer's SYN (`peerSyn tr = none`, phases `start`
and `synSent`):

* `owedReplies_rst_of_peerSyn_none`: in a log whose every entry is correct
  (`EventOk`), while no peer SYN was processed, every owed reply is a reset.
  In those phases `ActionOk` (RFC 9293 §3.10.7.3) allows only `.dropSilent`,
  `.replyRst`, `.reset` and `.process`; `.process` processes a SYN, which would
  make `peerSyn` defined, so the only reply ever demanded is `.rst`.
* `owedReplies_nil_of_synSent`: in phase `synSent`, a log that does not owe
  a reset first (`RowMatchesInc.no_owed_rst`) owes nothing. This is the
  hypothesis `owedReplies = []` that the queued bad-ACK reset
  (`CallsEv.connRstOwe`, §3.10.7.3 "send a reset <SEQ=SEG.ACK><CTL=RST>")
  needs so that the reset it sends answers the reply it owes.
-/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentOwed

theorem rxs_snoc (tr : List Event) (e : Event) :
    rxs (tr ++ [e]) = rxs tr ++ (match e.rx? with | some r => [r] | none => []) := by
  unfold rxs
  rw [List.filterMap_append]
  cases h : e.rx? <;> simp [h]

theorem peerSyn_none_of_snoc {tr : List Event} {e : Event}
    (h : peerSyn (tr ++ [e]) = none) : peerSyn tr = none := by
  unfold peerSyn at h ⊢
  rw [rxs_snoc, List.find?_append] at h
  cases hf : (rxs tr).find? (fun r => r.seg.isSyn && r.d.action == .process) with
  | none => rfl
  | some r => rw [hf] at h; simp at h

theorem peerSyn_snoc_received_none {tr : List Event} {x : Rx}
    (h : peerSyn (tr ++ [.received x]) = none) :
    (x.seg.isSyn && x.d.action == .process) = false := by
  unfold peerSyn at h
  rw [rxs_snoc, List.find?_append] at h
  cases hf : (rxs tr).find? (fun r => r.seg.isSyn && r.d.action == .process) with
  | some r => rw [hf] at h; simp at h
  | none =>
    rw [hf] at h
    simp only [Event.rx?, Option.none_or, List.find?_cons, List.find?_nil] at h
    cases hx : (x.seg.isSyn && x.d.action == .process) with
    | false => rfl
    | true => rw [hx] at h; simp at h

theorem phase_ne_synced_of_peerSyn_none {a : Agreed} {tr : List Event}
    (h : peerSyn tr = none) : phase a tr = .start ∨ phase a tr = .synSent := by
  unfold phase established
  simp only [h, Option.isSome_none, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  split <;> simp

/-- The action of a segment received before any peer SYN was processed is one
that demands no reply but a reset, or that processes a SYN. -/
theorem action_of_peerSyn_none {net : Network} {cfg : LocalConfig} {a : Agreed}
    {tr : List Event} {x : Rx}
    (hok : RecvOk net cfg a tr x) (hps : peerSyn tr = none) :
    x.d.action = .dropSilent ∨ x.d.action = .replyRst ∨ x.d.action = .reset ∨
      (x.d.action = .process ∧ x.seg.isSyn = true) := by
  obtain ⟨-, -, -, -, -, -, -, hact, -⟩ := hok
  split at hact
  · exact Or.inl hact
  · unfold ActionOk at hact
    dsimp only at hact
    split at hact
    · exact Or.inl hact
    · rcases phase_ne_synced_of_peerSyn_none (a := a) hps with hph | hph
      · rw [hph] at hact
        dsimp only at hact
        split at hact
        · rw [hact]; cases hr0 : x.seg.header.flags.rst <;> simp
        · split at hact
          · exact Or.inl hact
          · split at hact
            · rename_i hs
              rcases hact with hact | ⟨-, hact⟩
              · refine Or.inr (Or.inr (Or.inr ⟨hact, ?_⟩))
                unfold Segment.isSyn
                exact hs
              · exact Or.inr (Or.inl hact)
            · exact Or.inl hact
      · rw [hph] at hact
        dsimp only at hact
        split at hact
        · rw [hact]; cases hr0 : x.seg.header.flags.rst <;> simp
        · split at hact
          · rw [hact]; cases hr0 : x.seg.header.flags.rst <;> simp
          · split at hact
            · rw [hact]; cases ha0 : x.seg.header.flags.ack <;> simp
            · split at hact
              · rename_i hs
                -- A SYN leaving no send room may be answered with a reset (`noSendRoom`).
                rcases hact with hact | ⟨-, hact⟩
                · refine Or.inr (Or.inr (Or.inr ⟨hact, ?_⟩))
                  unfold Segment.isSyn
                  exact hs
                · exact Or.inr (Or.inl hact)
              · exact Or.inl hact

/-- Removing the reset a sent RST answers keeps only replies that were owed. -/
theorem mem_of_removeAnsweredRst {s : Segment} :
    ∀ {o o' : List Reply}, removeAnsweredRst s o = some o' → ∀ r ∈ o', r ∈ o := by
  intro o
  induction o with
  | nil => intro o' h; simp [removeAnsweredRst] at h
  | cons q rest ih =>
    intro o' h r hr
    cases q with
    | rst orig =>
      unfold removeAnsweredRst at h
      split at h
      · obtain rfl := Option.some.inj h
        exact List.mem_cons_of_mem _ hr
      · obtain ⟨o'', ho'', rfl⟩ := Option.map_eq_some_iff.mp h
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih ho'' r hr')
    | _ =>
      unfold removeAnsweredRst at h
      obtain ⟨o'', ho'', rfl⟩ := Option.map_eq_some_iff.mp h
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih ho'' r hr')

/-- While no peer SYN has been processed, every owed reply of a correct log is a reset. -/
theorem owedReplies_rst_of_peerSyn_none (net : Network) (cfg : LocalConfig) (a : Agreed) :
    ∀ (tr : List Event), (∀ pe ∈ withPrefix tr, EventOk net cfg a pe) → peerSyn tr = none →
      ∀ r ∈ owedReplies a tr, ∃ o, r = .rst o := by
  intro tr
  induction tr using List.reverseRecOn with
  | nil => intro _ _ r hr; simp [owedReplies, withPrefix, withPrefixAux] at hr
  | append_singleton tr e ih =>
    intro hok hps r hr
    rw [Progress.withPrefix_append] at hok
    have hok_tr : ∀ pe ∈ withPrefix tr, EventOk net cfg a pe :=
      fun pe hpe => hok pe (List.mem_append_left _ hpe)
    have hok_e : EventOk net cfg a (tr, e) := hok (tr, e) (by simp)
    have hps_tr := peerSyn_none_of_snoc hps
    have ih' := ih hok_tr hps_tr
    rw [ResetProgress.owedReplies_append] at hr
    unfold owedStep at hr
    dsimp only at hr
    cases e with
    | received x =>
      have hrecv : RecvOk net cfg a tr x := hok_e.2.2.2.2.2.2
      have hnps := peerSyn_snoc_received_none hps
      dsimp only at hr
      simp only [settleOwed_of_peerSyn_none x _ hps_tr] at hr
      rcases action_of_peerSyn_none hrecv hps_tr with hact | hact | hact | ⟨hact, hsyn⟩
      · have hd : demandedReply a tr x = none := by unfold demandedReply; rw [hact]
        simp only [hact, hd] at hr
        exact ih' r (by simpa using hr)
      · have hd : demandedReply a tr x = some (.rst x.seg) := by unfold demandedReply; rw [hact]
        have hr' : r ∈ owedReplies a tr ∨ r = .rst x.seg := by simpa [hact, hd] using hr
        rcases hr' with hr | rfl
        · exact ih' r hr
        · exact ⟨x.seg, rfl⟩
      · simp [hact] at hr
      · rw [hact, hsyn] at hnps; simp at hnps
    | sent t =>
      dsimp only at hr
      have hdrop : ∀ o : List Reply, r ∈ (match o with
          | [] => ([] : List Reply)
          | (q : Reply) :: rest =>
            if Reply.isAck q then rest.filter (fun q' : Reply => !(Reply.isAck q')) else rest) →
          r ∈ o := by
        intro o ho
        cases o with
        | nil => simp at ho
        | cons q rest =>
          dsimp only at ho
          split at ho
          · exact List.mem_cons_of_mem _ (List.mem_filter.mp ho).1
          · exact List.mem_cons_of_mem _ ho
      refine ih' r ?_
      split at hr
      · split at hr
        · rename_i o' hrm
          exact mem_of_removeAnsweredRst hrm r hr
        · exact hdrop _ hr
      · cases ho : owedReplies a tr with
        | nil => simp [ho] at hr
        | cons q rest =>
          rw [ho] at hr
          exact List.mem_cons_of_mem _ (List.mem_of_mem_filter hr)
    | closed _ _ => simp at hr
    | cwndReduced _ => exact ih' r hr
    | pathMtuReduced _ _ => exact ih' r hr
    | pathMtuConfirmed _ _ => exact ih' r hr
    | pathProbeRequested _ _ _ => exact ih' r hr
    | closeRequested _ => exact ih' r hr

/-- In phase `synSent`, a correct log that does not owe a reset first owes nothing. -/
theorem owedReplies_nil_of_synSent (net : Network) (cfg : LocalConfig) (a : Agreed)
    (tr : List Event) (hok : ∀ pe ∈ withPrefix tr, EventOk net cfg a pe)
    (hph : phase a tr = .synSent)
    (hno : ∀ o rest, owedReplies a tr ≠ .rst o :: rest) :
    owedReplies a tr = [] := by
  have hps : peerSyn tr = none := by
    unfold phase at hph
    cases hp : peerSyn tr with
    | none => rfl
    | some r =>
      rw [hp] at hph
      simp only [Option.isSome_some, Bool.true_and] at hph
      split at hph
      · cases hph
      · simp at hph
  cases ho : owedReplies a tr with
  | nil => rfl
  | cons q rest =>
    obtain ⟨o, rfl⟩ := owedReplies_rst_of_peerSyn_none net cfg a tr hok hps q (by rw [ho]; simp)
    exact absurd ho (hno o rest)

end TcpLayerTopHandshakeSynSentOwed
