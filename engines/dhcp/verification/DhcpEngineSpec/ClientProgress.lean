import DhcpEngineSpec.Satisfiable

/-! Local progress for RFC 2131 sections 4.1 and 4.4.5. Every reachable
client can drain and advance time, including at full queues and due
deadlines. This is not a scheduler-fairness assumption or trace filter. -/

namespace DhcpEngineSpec.ClientProgress

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def OffersValid (s : ClientState) : Prop :=
  ∀ offer ∈ s.offers, offer.serverId.isSome = true

private def ForOffers (p : Message → Prop) (s : ClientState) : Prop :=
  ∀ m ∈ s.offers, p m

private theorem timer_offers {c : ClientConfig} {r : Entropy} {s t : ClientState}
    {p : Message → Prop} (step : ClientTimer c r s t) (valid : ForOffers p s) :
    ForOffers p t := by
  cases step
  all_goals
    simp only [chooseOffer, startClient, retryClient, giveUpClient, beginRenewal,
      expireClient, newTransaction, emitClient, restartClient, scheduleRetry, scheduleRenewal]
    repeat' first | exact valid | split | (simp [ForOffers])

private theorem pump_offers {c : ClientConfig} {r : Entropy} {s t : ClientState}
    {p : Message → Prop} (step : ClientPump c r s t) : ForOffers p s → ForOffers p t := by
  induction step with
  | done => exact id
  | full => exact id
  | step timer _ ih => intro valid; exact ih (timer_offers timer valid)

private theorem input_offers {c : ClientConfig} {r : Entropy} {s t : ClientState} {m : Message}
    {p : Message → Prop} (step : ClientInputStep c r s m t) (valid : ForOffers p s)
    (received : s.phase = .selecting → actionable c s m = true → p m) : ForOffers p t := by
  cases step with
  | offer enabled phase =>
    change ∀ offer ∈ s.offers ++ [m], p offer
    intro offer member
    rcases List.mem_append.mp member with old | fresh
    · exact valid offer old
    · rw [List.mem_singleton] at fresh
      subst offer
      exact received phase enabled
  | discard => exact valid
  | inform => exact valid
  | nak => simp [ForOffers, nakClient, restartClient]
  | ack =>
    simp only [acceptAck, expireClient, restartClient]
    repeat' first | exact valid | split | (simp [ForOffers])

private theorem operation_offers {c : ClientConfig} {r : Entropy} {s t : ClientState}
    {action : ClientAction} {observation : ClientObservation} {p : Message → Prop}
    (step : ClientOperation c r s action observation t) (valid : ForOffers p s)
    (received : ∀ m u, action = .receive m → u.phase = .selecting →
      actionable c u m = true → p m) :
    ForOffers p t := by
  cases step with
  | tick advance => cases advance with | current pump => exact pump_offers pump valid
  | receive pump _ input => exact input_offers input (pump_offers pump valid) (received _ _ rfl)
  | fullReceive pump _ | fullProbe pump _ _ _ | staleProbe pump _ | busy pump _ =>
    exact pump_offers pump valid
  | drainEmpty | drain => exact valid
  | clear pump _ _ _ | conflict pump _ _ _ | boot pump _ _ | changed pump _ | inform pump _ _ _ | early pump _ _ _ | release pump _ _ =>
    have middle := pump_offers pump valid
    simp only [bindClient, declineClient, bootClient, startInform, releaseClient,
      beginRenewal, newTransaction, scheduleRetry, scheduleRenewal, emitClient, restartClient]
    repeat' first | exact middle | split | (simp [ForOffers])

/-- A retained offer either survives a transition or comes from its
actionable receive. The property is independent of client configuration. -/
theorem transition_offer_property {c : ClientConfig} {r : Entropy} {s t : ClientState}
    {action : ClientAction} {observation : ClientObservation} {p : Message → Prop}
    (step : ClientTransition c r s action observation t) (valid : ∀ m ∈ s.offers, p m)
    (received : ∀ m u, action = .receive m → u.phase = .selecting →
      actionable c u m = true → p m) :
    ∀ m ∈ t.offers, p m := by
  cases step with
  | step operation pump => exact pump_offers pump (operation_offers operation valid received)

theorem transition_offers {c : ClientConfig} {r : Entropy} {s t : ClientState}
    {action : ClientAction} {observation : ClientObservation}
    (step : ClientTransition c r s action observation t) (valid : OffersValid s) : OffersValid t := by
  refine transition_offer_property step valid ?_
  intro m u _ phase enabled
  grind only [DhcpEngineSpec.actionable]

theorem run_offers {c : ClientConfig} {r : Entropy} {actions observations s}
    (run : ClientRun c r actions observations s) : OffersValid s := by
  induction run with
  | nil => simp [OffersValid]
  | append _ step ih => exact transition_offers step ih

private theorem restart_quiet (c : ClientConfig) (r : Entropy) (s : ClientState) (delay : Nat) :
    timerKind c (restartClient r s delay) = none := by
  have future : ¬ s.now + delay + 1000 + (r.bounded s.entropyIndex 9000).val ≤ s.now := by omega
  simp [timerKind, restartClient, reached, future]

private theorem deadline_safe {c : ClientConfig} {s : ClientState} {l : Lease} {kind : TimerKind}
    (observed : timerKind c s = some kind) (notExpiry : kind ≠ .expire)
    (notCandidate : kind ≠ .candidateExpire) (lease : s.lease = some l) :
    reached s.now l.expires = false ∧
      s.candidate.any (fun candidate => reached s.now candidate.lease.expires) = false := by
  have expiry : reached s.now l.expires = false := by
    cases expired : reached s.now l.expires with
    | false => rfl
    | true => simp [timerKind, lease, expired] at observed; exact (notExpiry observed.symm).elim
  refine ⟨expiry, ?_⟩
  cases candidate : s.candidate.any (fun candidate => reached s.now candidate.lease.expires) with
  | false => rfl
  | true => simp [timerKind, lease, expiry, candidate] at observed; exact (notCandidate observed.symm).elim

private theorem rebind_quiet {c : ClientConfig} {r : Entropy} {s : ClientState} {l : Lease}
    (kind : timerKind c s = some .rebind) (lease : s.lease = some l) :
    timerKind c (beginRenewal c r s l true) = none := by
  obtain ⟨expiry, candidate⟩ := deadline_safe kind (by decide) (by decide) lease
  cases target : l.expires with
  | none =>
    simp only [reached] at candidate
    simp [timerKind, beginRenewal, newTransaction, emitClient, scheduleRenewal,
      lease, target, reached, candidate]
  | some time =>
    have future : ¬ s.now + max ((time - s.now) / 2) 60000 ≤ s.now := by
      have lower := Nat.le_max_right ((time - s.now) / 2) 60000
      omega
    have live : ¬ time ≤ s.now := by simpa [reached, target] using expiry
    simp only [reached] at candidate
    simp [timerKind, beginRenewal, newTransaction, emitClient, scheduleRenewal,
      lease, target, reached, live, candidate, future]

private theorem renew_quiet {c : ClientConfig} {r : Entropy} {s : ClientState} {l : Lease}
    (kind : timerKind c s = some .renew) (lease : s.lease = some l) :
    timerKind c (beginRenewal c r s l false) = none := by
  obtain ⟨expiry, candidate⟩ := deadline_safe kind (by decide) (by decide) lease
  have phase : s.phase = .bound := by grind (splits := 32) only [timerKind]
  have rebinding : reached s.now l.t2 = false := by
    cases due : reached s.now l.t2 with
    | false => rfl
    | true => simp [timerKind, lease, expiry, candidate, phase, due] at kind
  cases target : l.t2 with
  | none =>
    simp_all [timerKind, beginRenewal, newTransaction, emitClient, scheduleRenewal, reached]
  | some time =>
    have future : ¬ s.now + max ((time - s.now) / 2) 60000 ≤ s.now := by
      have lower := Nat.le_max_right ((time - s.now) / 2) 60000
      omega
    simp_all [timerKind, beginRenewal, newTransaction, emitClient, scheduleRenewal, reached]

private theorem clear_retry_quiet {c : ClientConfig} {s : ClientState}
    (kind : timerKind c s = some .retry) (tries : Nat) :
    timerKind c { s with nextAt := none, tries := tries } = none := by
  grind (splits := 64) only [timerKind, reached, Option.any_none]

private theorem timer_growth_or_quiet {c : ClientConfig} {r : Entropy} {s t : ClientState}
    (step : ClientTimer c r s t) : s.outputs.length < t.outputs.length ∨ timerKind c t = none := by
  cases step with
  | expire => exact .inr (restart_quiet _ _ _ _)
  | candidateExpire => exact .inr (restart_quiet _ _ _ _)
  | renew _ kind lease => exact .inr (renew_quiet kind lease)
  | rebind _ kind lease => exact .inr (rebind_quiet kind lease)
  | choose => exact .inl (by simp [chooseOffer, scheduleRetry, emitClient])
  | start =>
    apply Or.inl
    simp only [startClient]
    split <;> simp [scheduleRetry, emitClient, newTransaction]
  | giveUp =>
    apply Or.inl
    simp only [giveUpClient]
    repeat' split
    all_goals simp [restartClient]
  | rejectOffers kind _ _ =>
    have phase : s.phase = .selecting := by grind (splits := 32) only [timerKind]
    exact .inl (by simp [retryClient, phase, scheduleRetry, emitClient])
  | retry kind _ =>
    simp only [retryClient]
    split
    all_goals first
      | (apply Or.inl; simp [scheduleRetry, scheduleRenewal, emitClient]; done)
      | (apply Or.inr; exact clear_retry_quiet kind (s.tries + 1))

private theorem timer_lease {c : ClientConfig} {s : ClientState} {kind : TimerKind}
    (observed : timerKind c s = some kind)
    (needed : kind = .expire ∨ kind = .renew ∨ kind = .rebind) :
    ∃ lease, s.lease = some lease := by
  cases lease : s.lease with
  | some l => exact ⟨l, rfl⟩
  | none => grind (splits := 64) only [timerKind, Option.any_none]

private theorem timer_enabled {c : ClientConfig} {r : Entropy} {s : ClientState} {kind : TimerKind}
    (observed : timerKind c s = some kind) (valid : OffersValid s) (room : ClientOutputRoom c s) :
    ∃ next, ClientTimer c r s next := by
  cases kind with
  | expire =>
    obtain ⟨l, lease⟩ := timer_lease observed (.inl rfl)
    exact ⟨_, .expire s l observed lease⟩
  | candidateExpire => exact ⟨_, .candidateExpire s observed⟩
  | renew =>
    obtain ⟨l, lease⟩ := timer_lease observed (.inr (.inl rfl))
    exact ⟨_, .renew s l observed lease⟩
  | rebind =>
    obtain ⟨l, lease⟩ := timer_lease observed (.inr (.inr rfl))
    exact ⟨_, .rebind s l observed lease⟩
  | start => exact ⟨_, .start s observed room⟩
  | retry => exact ⟨_, .retry s observed room⟩
  | giveUp => exact ⟨_, .giveUp s observed room⟩
  | choose =>
    by_cases rejected : ∀ offer ∈ s.offers, acceptableOffer c offer = false
    · exact ⟨_, .rejectOffers s observed rejected room⟩
    · have accepted : ∃ offer ∈ s.offers, acceptableOffer c offer = true := by
        by_contra absent
        apply rejected
        intro offer member
        cases good : acceptableOffer c offer with
        | false => rfl
        | true => exact (absent ⟨offer, member, good⟩).elim
      obtain ⟨offer, member, good⟩ := accepted
      exact ⟨_, .choose s offer observed member (valid offer member) good room⟩

/-- Every finite current-clock pump terminates. Ordinary timers either
increase the bounded FIFO until it applies backpressure, or become quiet.
Mandatory deadlines terminate independently of ordinary queue room. -/
theorem pump_exists {c : ClientConfig} {r : Entropy} {s : ClientState}
    (valid : OffersValid s) : ∃ next, ClientPump c r s next := by
  have total : ∀ n s, c.outputCapacity - s.outputs.length = n → OffersValid s →
      ∃ next, ClientPump c r s next := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s measure valid
      cases observed : timerKind c s with
      | none => exact ⟨s, .done s observed⟩
      | some kind =>
        by_cases room : ClientOutputRoom c s
        · obtain ⟨next, timer⟩ := timer_enabled (r := r) observed valid room
          rcases timer_growth_or_quiet timer with grew | quiet
          · have smaller : c.outputCapacity - next.outputs.length < n := by
              dsimp only [ClientOutputRoom] at room
              omega
            obtain ⟨last, rest⟩ := ih _ smaller next rfl (timer_offers timer valid)
            exact ⟨last, .step timer rest⟩
          · exact ⟨next, .step timer (.done next quiet)⟩
        · cases kind with
          | expire =>
            obtain ⟨lease, present⟩ := timer_lease observed (.inl rfl)
            exact ⟨_, .step (.expire s lease observed present) (.done _ (restart_quiet _ _ _ _))⟩
          | candidateExpire =>
            exact ⟨_, .step (.candidateExpire s observed) (.done _ (restart_quiet _ _ _ _))⟩
          | renew =>
            obtain ⟨lease, present⟩ := timer_lease observed (.inr (.inl rfl))
            exact ⟨_, .step (.renew s lease observed present) (.done _ (renew_quiet observed present))⟩
          | rebind =>
            obtain ⟨lease, present⟩ := timer_lease observed (.inr (.inr rfl))
            exact ⟨_, .step (.rebind s lease observed present) (.done _ (rebind_quiet observed present))⟩
          | choose | start | retry | giveUp =>
            exact ⟨s, .full s room (by simp [observed]) (by simp [observed])
              (by simp [observed]) (by simp [observed])⟩
  exact total _ s rfl valid

/-- A completed pump is already terminal, including when ordinary room
is exhausted. Mandatory lease deadlines are never hidden by that case. -/
theorem pump_terminal {c : ClientConfig} {r : Entropy} {s t : ClientState}
    (pump : ClientPump c r s t) : ClientPump c r t t := by
  induction pump with
  | done s quiet => exact .done s quiet
  | full s full expire candidate renew rebind => exact .full s full expire candidate renew rebind
  | step _ _ ih => exact ih

private theorem drain_enabled {c : ClientConfig} {r : Entropy} {s : ClientState}
    (valid : OffersValid s) :
    ∃ output next, ClientTransition c r s .drain (.output output) next := by
  cases queue : s.outputs with
  | nil =>
    obtain ⟨next, pump⟩ := pump_exists (r := r) valid
    exact ⟨none, next, .step (.drainEmpty s queue) pump⟩
  | cons output rest =>
    obtain ⟨next, pump⟩ := pump_exists (r := r) (s := { s with outputs := rest }) valid
    exact ⟨some output, next, .step (.drain s output rest queue) pump⟩

private theorem tick_enabled {c : ClientConfig} {r : Entropy} {s : ClientState}
    (valid : OffersValid s) (milliseconds : Nat) :
    ∃ next, ClientTransition c r s (.tick milliseconds) .consumed next := by
  obtain ⟨next, pump⟩ := pump_exists (r := r) (s := { s with now := s.now + milliseconds }) valid
  exact ⟨next, .step (.tick (.current pump)) (pump_terminal pump)⟩

private theorem timer_now {c : ClientConfig} {r : Entropy} {s t : ClientState}
    (timer : ClientTimer c r s t) : t.now = s.now := by
  cases timer
  all_goals
    simp only [expireClient, chooseOffer, startClient, retryClient, giveUpClient,
      restartClient, beginRenewal, newTransaction, scheduleRetry, scheduleRenewal, emitClient]
    repeat' first | rfl | split

private theorem pump_now {c : ClientConfig} {r : Entropy} {s t : ClientState}
    (pump : ClientPump c r s t) : t.now = s.now := by
  induction pump with
  | done | full => rfl
  | step timer _ ih => exact ih.trans (timer_now timer)

theorem tick_advances {c : ClientConfig} {r : Entropy} {s t : ClientState} {milliseconds : Nat}
    {observation : ClientObservation}
    (step : ClientTransition c r s (.tick milliseconds) observation t) :
    observation = .consumed ∧ t.now = s.now + milliseconds := by
  cases step with
  | step operation after =>
    cases operation with
    | tick advance =>
      cases advance with
      | current before => exact ⟨rfl, (pump_now after).trans (pump_now before)⟩

/-- RFC 2131 Figure 5 and section 4.4: a received message is always one of
the five input steps. Not actionable: discarded. Actionable: an offer
while SELECTING, the DHCPACK while INFORMING, otherwise a DHCPNAK, or a
DHCPACK that `ackFor` matches and that carries a lease. -/
theorem input_exists (c : ClientConfig) (r : Entropy) (s : ClientState) (m : Message) :
    ∃ u, ClientInputStep c r s m u := by
  cases h : actionable c s m with
  | false => exact ⟨s, .discard s m h⟩
  | true =>
    by_cases hs : s.phase = .selecting
    · exact ⟨_, .offer s m h hs⟩
    by_cases hi : s.phase = .informing
    · exact ⟨_, .inform s m h hi⟩
    by_cases hn : m.msgType = .nak
    · exact ⟨_, .nak s m h hs hi hn⟩
    have hack : m.msgType = .ack ∧ (leaseFrom s.requestAt m).isSome = true := by
      have hs' : (s.phase == .selecting) = false := by simp [hs]
      have hi' : (s.phase == .informing) = false := by simp [hi]
      have hn' : (m.msgType == .nak) = false := by simp [hn]
      unfold actionable at h
      simp only [hs', hi', hn', Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.and_eq_true]
        at h
      obtain ⟨-, h⟩ := h
      split at h
      · exact absurd h (by simp)
      split at h
      · obtain ⟨hf, hl⟩ := Bool.and_eq_true _ _ ▸ h
        unfold ackFor at hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hf
        exact ⟨hf.1, hl⟩
      · exact absurd h (by simp)
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hack.2
    exact ⟨_, .ack s m l h hs hi hack.1 hl⟩

/-- RFC 2131 sections 4.1 and 4.4: at every state a spec run reaches, every
received message has an allowed transition. The due timers run first;
with room the message is an input step (`receive`), without room it is
handed back (`fullReceive`). A receive is never refused. -/
theorem receive_enabled {c : ClientConfig} {r : Entropy} {actions observations s}
    (run : ClientRun c r actions observations s) (m : Message) :
    ∃ o t, ClientTransition c r s (.receive m) o t := by
  have valid := run_offers run
  obtain ⟨t, pump⟩ := pump_exists (r := r) valid
  have valid_t : OffersValid t := pump_offers (p := fun m => m.serverId.isSome = true) pump valid
  by_cases room : ClientRoom c t
  · obtain ⟨u, input⟩ := input_exists c r t m
    have valid_u : OffersValid u :=
      input_offers (p := fun m => m.serverId.isSome = true) input valid_t
        (fun _ enabled => by grind only [DhcpEngineSpec.actionable])
    obtain ⟨w, after⟩ := pump_exists (r := r) valid_u
    exact ⟨_, w, .step (.receive pump room input) after⟩
  · exact ⟨_, t, .step (.fullReceive pump room) (pump_terminal pump)⟩

/-- RFC 2131 section 4.4: at every state a spec run reaches, a drain has an
allowed transition (the oldest output, or none). -/
theorem drain_enabled_run {c : ClientConfig} {r : Entropy} {actions observations s}
    (run : ClientRun c r actions observations s) :
    ∃ o t, ClientTransition c r s .drain o t := by
  obtain ⟨output, next, drain⟩ := drain_enabled (r := r) (run_offers run)
  exact ⟨_, next, drain⟩

/-- Every reachable client state can drain, then accept any clock
advance, including a positive one. This includes full ordinary output,
pending probes and mandatory deadlines; no input or consumer fairness
is assumed to establish the existence of these two local operations. -/
theorem reachable_drain_then_tick {c : ClientConfig} {r : Entropy} {actions observations s}
    (run : ClientRun c r actions observations s) (milliseconds : Nat) :
    ∃ output middle next,
      ClientTransition c r s .drain (.output output) middle ∧
      ClientTransition c r middle (.tick milliseconds) .consumed next ∧
      next.now = middle.now + milliseconds := by
  obtain ⟨output, middle, drain⟩ := drain_enabled (r := r) (run_offers run)
  obtain ⟨next, tick⟩ := tick_enabled (r := r) (transition_offers drain (run_offers run)) milliseconds
  exact ⟨output, middle, next, drain, tick, (tick_advances tick).2⟩

/-- The same drain and positive-time progress are taken by the actual
example step function at every state it reaches, not just permitted by
independently chosen transitions. -/
theorem model_drain_then_tick {c : ClientConfig} {r : Entropy} {s : ClientState}
    (sound : c.Sound) (reachable : (Satisfiable.client c).Reachable c r s) (milliseconds : Nat) :
    let drained := (Satisfiable.client c).step r s .drain
    let ticked := (Satisfiable.client c).step r drained.2 (.tick milliseconds)
    (∃ output, drained.1 = some (.output output)) ∧ ticked.1 = some .consumed ∧
      ticked.2.now = drained.2.now + milliseconds := by
  intro drained ticked
  obtain ⟨_, _, run⟩ := Satisfiable.client_reachable_run sound reachable
  obtain ⟨output, next, drain⟩ := drain_enabled (r := r) (run_offers run)
  have actualDrain := Satisfiable.clientStep_spec ⟨.output output, next, drain⟩
  have isDrain : ∀ observation next, ClientTransition c r s .drain observation next →
      ∃ output, observation = .output output := by
    intro observation next transition
    cases transition with
    | step operation _ => cases operation <;> exact ⟨_, rfl⟩
  have validNext := transition_offers actualDrain (run_offers run)
  obtain ⟨last, tick⟩ := tick_enabled (r := r) validNext milliseconds
  have actualTick := Satisfiable.clientStep_spec ⟨.consumed, last, tick⟩
  have reportDrain : drained = (some (Satisfiable.clientStep c r s .drain).1,
      (Satisfiable.clientStep c r s .drain).2) :=
    Satisfiable.clientReport_enabled ⟨_, _, drain⟩
  have reportTick : ticked = (some (Satisfiable.clientStep c r drained.2 (.tick milliseconds)).1,
      (Satisfiable.clientStep c r drained.2 (.tick milliseconds)).2) :=
    Satisfiable.clientReport_enabled (s := drained.2) ⟨_, _, tick⟩
  obtain ⟨output', hd⟩ := isDrain _ _ actualDrain
  obtain ⟨hc, hn⟩ := tick_advances actualTick
  have hdrained : drained.2 = (Satisfiable.clientStep c r s .drain).2 := by rw [reportDrain]
  refine ⟨⟨output', by rw [reportDrain, hd]⟩, by rw [reportTick, hdrained, hc], ?_⟩
  rw [reportTick, hdrained, hn]

/-- Exercise a nonempty drain and a positive tick after the existing
actual model has acquired a lease and reached RENEWING. -/
theorem nonempty_progress :
    ∃ actions observations middle next,
      ClientRun Satisfiable.exampleClient Satisfiable.exampleEntropy actions observations Satisfiable.cRenewing ∧
      ClientTransition Satisfiable.exampleClient Satisfiable.exampleEntropy Satisfiable.cRenewing .drain
        (.output (some (.checkAddress 0xc000020a 0 [2, 0, 0, 0, 0, 1]))) middle ∧
      ClientTransition Satisfiable.exampleClient Satisfiable.exampleEntropy middle (.tick 1) .consumed next ∧
      next.now = middle.now + 1 := by
  let middle : ClientState := { Satisfiable.cRenewing with outputs := Satisfiable.cRenewing.outputs.tail }
  let next : ClientState := { middle with now := middle.now + 1 }
  refine ⟨_, _, middle, next, Satisfiable.client_example_run.2.2.2.2.2, ?_, ?_, rfl⟩
  · exact .step (.drain _ _ _ (by decide)) (.done _ (by decide))
  · exact .step (.tick (.current (.done _ (by decide)))) (.done _ (by decide))

#print axioms transition_offers
#print axioms run_offers
#print axioms pump_terminal
#print axioms pump_exists
#print axioms tick_advances
#print axioms input_exists
#print axioms receive_enabled
#print axioms reachable_drain_then_tick
#print axioms model_drain_then_tick
#print axioms nonempty_progress

end DhcpEngineSpec.ClientProgress
