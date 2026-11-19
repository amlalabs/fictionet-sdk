import TlsQuietClient
import TlsSecretsHeld
import TlsSharesGenerated

/-! # `quiet_reachable` on a walk: the client window at a service position

Decision 17 and R6. `quiet_client_window` is a state lemma: it takes
`ClientMessagesInv` and "no early data pending" as hypotheses, which
`Reachable` gives on a byte stream. A QUIC mode is a walk of `EventStep`s
(`QuicTlsService`), not a stream run, so the invariants are lifted over
`EventStep` here. Each lifting uses the one `commit` proof of its invariant,
the same proof the stream's `Step` lifting uses:

- `MessagesKept.eventStep`, `WindowShape.eventStep`,
  `NoEarlyRequest.eventStep`, `EarlyWriteKept.eventStep` and
  `SecretsHeld.eventStep` (a sent message is committed with the engine's
  checks and sender checks, a taken one with its checks, a refusal erases,
  a secret changes nothing);
- `WalkKept` bundles them; it holds at a fresh state and at every position
  of a walk (`QuicTlsService.kept`) and along every event path
  (`EventPath.kept`).

Then `quiet_client_position`: at a position of a QUIC client service whose
mode offers no 0-RTT, a live state holding the server's Finished and not
its own reaches, by own events alone, a state that has sent its Finished
and owes QUIC nothing after the history so far. Before each message it hands
QUIC, the secret of that message's level and direction is in the history
(RFC 9001 section 4.1.4, the service's `keysFirst` for the extended events):
the state holds it (`sent_secret_held`, from `SecretsHeld`) and the path
reported every secret the state holds. The only hypotheses are the
configuration's `Supported`, the side, the mode, and the position's own
flags.
-/

namespace TlsEngine

noncomputable section

variable {w : Codec} {k : Crypto} {cfg : Config}

/-! ## One lifting per invariant -/

theorem MessagesKept.eventStep {c d : State} {ev : QuicEvent} (h : MessagesKept w k cfg c)
    (step : EventStep w k cfg c ev d) : MessagesKept w k cfg d := by
  cases step with
  | sent _ order checked sender => exact h.commit order (messageFacts_of_checks checked fun _ => sender)
  | took _ order checked =>
    exact h.commit order (messageFacts_of_checks checked fun own => absurd own (Side.peer_ne _))
  | refused => exact MessagesKept.erase w k cfg _
  | aborted => exact MessagesKept.erase w k cfg _
  | secret => exact h

theorem WindowShape.eventStep {c d : State} {ev : QuicEvent} (h : WindowShape c)
    (step : EventStep w k cfg c ev d) : WindowShape d := by
  cases step with
  | sent _ order => exact h.commit order
  | took _ order => exact h.commit order
  | refused => exact WindowShape.erase _
  | aborted => exact WindowShape.erase _
  | secret => exact h

theorem NoEarlyRequest.eventStep {c d : State} {ev : QuicEvent} (h : NoEarlyRequest c)
    (step : EventStep w k cfg c ev d) : NoEarlyRequest d := by
  cases step with
  | sent _ order checked =>
    exact h.commit order (earlyFacts_of_checks checked) (eoed_of_checks checked)
  | took _ order checked =>
    exact h.commit order (earlyFacts_of_checks checked) (eoed_of_checks checked)
  | refused => exact NoEarlyRequest.erase _
  | aborted => exact NoEarlyRequest.erase _
  | secret => exact h

theorem EarlyWriteKept.eventStep {c d : State} {ev : QuicEvent} (h : EarlyWriteKept w cfg c)
    (step : EventStep w k cfg c ev d) : EarlyWriteKept w cfg d := by
  cases step with
  | sent _ order checked => exact h.commit order (earlyFacts_of_checks checked)
  | took _ order checked => exact h.commit order (earlyFacts_of_checks checked)
  | refused => exact EarlyWriteKept.erase w cfg _
  | aborted => exact EarlyWriteKept.erase w cfg _
  | secret => exact h

theorem SecretsHeld.eventStep (services : RecordServicesOk w k) {c d : State} {ev : QuicEvent}
    (h : SecretsHeld c) (shape : WindowShape c) (step : EventStep w k cfg c ev d) :
    SecretsHeld d := by
  cases step with
  | sent _ order checked => exact h.commit services shape order (commitFacts_of_checks checked)
  | took _ order checked => exact h.commit services shape order (commitFacts_of_checks checked)
  | refused => exact SecretsHeld.erase _
  | aborted => exact SecretsHeld.erase _
  | secret => exact h

/-! ## Every position of a walk -/

/-- The stream invariants the client window reads, together. -/
def WalkKept (w : Codec) (k : Crypto) (cfg : Config) (c : State) : Prop :=
  MessagesKept w k cfg c ∧ WindowShape c ∧ NoEarlyRequest c ∧ EarlyWriteKept w cfg c ∧
    SecretsHeld c

theorem WalkKept.fresh {c : State} (fresh : FreshState c) : WalkKept w k cfg c := by
  obtain ⟨now, shares, counter, _, rfl⟩ := fresh
  refine ⟨?_, ?_, ?_, fun _ => ?_, ?_⟩
  · simp [MessagesKept, LaterPhase]
  · simp [WindowShape, BeforeServerFinished, InClientWindow]
  · simp [NoEarlyRequest]
  · simp [helloOf_none]
  · simp [SecretsHeld, EarlyPhase]

theorem WalkKept.eventStep (services : RecordServicesOk w k) {c d : State} {ev : QuicEvent}
    (h : WalkKept w k cfg c) (step : EventStep w k cfg c ev d) : WalkKept w k cfg d :=
  ⟨h.1.eventStep step, h.2.1.eventStep step, h.2.2.1.eventStep step, h.2.2.2.1.eventStep step,
    h.2.2.2.2.eventStep services h.2.1 step⟩

theorem EventPath.kept (services : RecordServicesOk w k) {c d : State} {events : List QuicEvent}
    (path : EventPath w k cfg c events d) (h : WalkKept w k cfg c) : WalkKept w k cfg d := by
  induction path with
  | nil => exact h
  | cons step _ ih => exact ih (h.eventStep services step)

/-- Every position of a service's walk keeps the stream invariants. -/
theorem QuicTlsService.kept (svc : QuicTlsService w) (services : RecordServicesOk w svc.k) :
    ∀ (p : Nat) (c : State), svc.states[p]? = some c → WalkKept w svc.k svc.cfg c := by
  intro p
  induction p with
  | zero =>
    intro c at_
    obtain ⟨c0, at0, prepared, fits⟩ := svc.fresh
    rw [at0] at at_
    cases at_
    exact WalkKept.fresh (prepared.freshState fits)
  | succ p ih =>
    intro d at_
    have lt : p < svc.events.length := by
      have := (List.getElem?_eq_some_iff.mp at_).1
      have len := svc.walk.1
      omega
    obtain ⟨ev, hev⟩ : ∃ ev, svc.events[p]? = some ev := ⟨_, List.getElem?_eq_getElem lt⟩
    obtain ⟨c, d', atc, atd, step⟩ := svc.walk.2 p ev hev
    rw [atd] at at_
    cases at_
    exact (ih c atc).eventStep services step

/-! ## The window at a position -/

/-- `reachable_clientMessagesInv`, at a walk state. -/
theorem WalkKept.clientMessagesInv {c : State} (h : WalkKept w k cfg c)
    (client : cfg.side = .client) (server : c.serverFinished = true)
    (own : c.clientFinished = false) : ClientMessagesInv w k cfg c := by
  obtain ⟨⟨hEnded, hAccepted, hRequest, hType, hPromise⟩, ⟨before, window, connected, response⟩,
    noRequest, _, _⟩ := h
  have notCert := noRequest.2.2.2
  have phase : c.phase = .clientStart ∨ c.phase = .clientVerify ∨ c.phase = .clientFinished := by
    cases hph : c.phase <;> simp_all [BeforeServerFinished, InClientWindow]
  refine ⟨phase, response (by rcases phase with h | h | h <;> simp [h]), ?_, ?_, ?_, hRequest,
    hType, hPromise client⟩
  · intro a n
    have := hAccepted a n
    rcases phase with h | h | h <;> simp_all [LaterPhase]
  · intro a
    have psk := noRequest.1 a
    cases hr : c.initialRequest with
    | none => rfl
    | some _ =>
      have := noRequest.2.1 (by simp [hr])
      rw [this] at psk
      cases psk
  · intro n
    have := hEnded n
    intro h
    simp [LaterPhase, h] at this

/-- `noEarly_of_earlyWrite`, at a walk state. -/
theorem WalkKept.noEarly {c : State} (h : WalkKept w k cfg c) (client : cfg.side = .client)
    (none_ : c.earlyWrite = none) : ¬ (c.earlyAccepted = true ∧ c.earlyEnded = false) := by
  rintro ⟨accepted, waiting⟩
  have := ((h.2.2.2.1 client).2.2.2.2.2.2 accepted waiting).2.2.1
  rw [none_] at this
  cases this

/-- RFC 9001 section 4.1.4 with RFC 8446 section 7.1: a live walk state
that hands QUIC a message at a level other than Initial holds the secret of
that level in its own direction. -/
theorem sent_secret_held {c d : State} {l : Level} {m : Body} (h : WalkKept w k cfg c)
    (step : EventStep w k cfg c (.sent l m) d) (level : l ≠ .initial) :
    ∃ s, levelSecret c l (decide (cfg.side = .client)) = some s := by
  obtain ⟨_, ⟨before, window, connected, _⟩, _, _, ⟨h1, h2, h3, _⟩⟩ := h
  have ne {s : Bytes} (len : s.length = c.hash.length) : s ≠ [] := fun e => by
    rw [e] at len
    exact absurd len.symm (Nat.ne_of_gt (HashAlg.length_pos _))
  have n1 : ¬ EarlyPhase c.phase → c.clientFinished = false → c.clientHandshakeSecret ≠ [] :=
    fun a b => ne (h1 a b).1
  have n2 : ¬ EarlyPhase c.phase → c.serverFinished = false → c.serverHandshakeSecret ≠ [] :=
    fun a b => ne (h2 a b)
  have n3 : c.serverFinished = true → c.clientApplicationSecret ≠ [] ∧
      c.serverApplicationSecret ≠ [] := fun a => ⟨ne (h3 a).1, ne (h3 a).2.1⟩
  clear h1 h2 h3 ne
  cases step with
  | sent _ order _ _ _ hl =>
    cases hs : cfg.side <;> rw [hs] at order <;> cases m <;> cases hph : c.phase <;>
      simp_all [nextPhase, stateLevel, messageLevel, levelSecret, EarlyPhase,
        BeforeServerFinished, InClientWindow] <;>
      (try subst hl) <;> (try simp_all)
    all_goals (obtain ⟨_, _, rfl⟩ := order; simp_all)

/-- Events from one state are determined by the state and the events. -/
theorem EventStep.deterministic {c d d' : State} {ev : QuicEvent}
    (one : EventStep w k cfg c ev d) (two : EventStep w k cfg c ev d') : d = d' := by
  cases one with
  | sent _ order =>
    cases two with
    | sent _ order' => rw [order] at order'; cases order'; rfl
  | took _ order =>
    cases two with
    | took _ order' => rw [order] at order'; cases order'; rfl
  | refused => cases two; rfl
  | aborted => cases two; rfl
  | secret => cases two; rfl

theorem EventPath.deterministic {c d d' : State} {events : List QuicEvent}
    (one : EventPath w k cfg c events d) (two : EventPath w k cfg c events d') : d = d' := by
  induction one generalizing d' with
  | nil => cases two; rfl
  | cons step _ ih =>
    cases two with
    | cons step' rest' =>
      rw [step.deterministic step'] at ih
      exact ih rest'

theorem EventPath.split {c e : State} {pre post : List QuicEvent} {ev : QuicEvent}
    (path : EventPath w k cfg c (pre ++ ev :: post) e) :
    ∃ c' d', EventPath w k cfg c pre c' ∧ EventStep w k cfg c' ev d' ∧
      EventPath w k cfg d' post e := by
  induction pre generalizing c with
  | nil =>
    cases path with
    | cons step rest => exact ⟨c, _, .nil c, step, rest⟩
  | cons x pre ih =>
    cases path with
    | cons step rest =>
      obtain ⟨c', d', p1, s, p2⟩ := ih rest
      exact ⟨c', d', .cons step p1, s, p2⟩

/-- The client window at a position of a QUIC service, from the fact of the
position that no accepted early data is pending. Without 0-RTT it always
holds (`quiet_client_position`); with 0-RTT it holds when the server did not
accept early data, and TlsQuietEarly.lean shows the client stuck when it
did. -/
theorem quiet_client_position_of (svc : QuicTlsService w)
    (supported : Supported w svc.k svc.cfg) (client : svc.cfg.side = .client) {p : Nat}
    {c : State} (at_ : svc.states[p]? = some c)
    (owes : c.serverFinished = true ∧ c.clientFinished = false) (running : c.failed = false)
    (noEarly : ¬ (c.earlyAccepted = true ∧ c.earlyEnded = false)) :
    ∃ events d, EventPath w svc.k svc.cfg c events d ∧
      OwnEvents w svc.k svc.cfg c (svc.events.take p) events ∧
      QuietAfter svc.cfg (svc.events.take p ++ events) d ∧
      d.clientFinished = true ∧ d.failed = false ∧
      ∀ pre l m post, events = pre ++ .sent l m :: post → l ≠ .initial →
        ∃ s, QuicEvent.secret l true s ∈ svc.events.take p ++ pre := by
  have kept := svc.kept supported.recordServices p c at_
  have inv := kept.clientMessagesInv client owes.1 owes.2
  obtain ⟨events, d, path, own, quiet, finished, failed⟩ :=
    quiet_client_window supported inv client owes running noEarly (svc.events.take p)
  refine ⟨events, d, path, own, quiet, finished, failed, ?_⟩
  intro pre l m post eq level
  obtain ⟨c', path', held⟩ := own.2.2 pre l m post eq
  rw [eq] at path
  obtain ⟨c'', d', prePath, step, _⟩ := path.split
  rw [prePath.deterministic path'] at step
  obtain ⟨s, hs⟩ := sent_secret_held ((path'.kept supported.recordServices kept)) step level
  rw [client] at hs
  exact ⟨s, held l true s (by simpa using hs)⟩

/-- Decision 17 with R6: `quiet_reachable` in the client window, at a
position of a QUIC service. A client service whose mode offers no 0-RTT,
at a live position holding the server's Finished and not its own, reaches
by own events alone (RFC 9001 sections 4.1.3 and 4.1.4) a state that has
sent its Finished and owes QUIC nothing after the history so far
(`QuietAfter`). Every secret it reports is new to the history, and before
each message it hands QUIC the secret of that message's level and
direction is in the history (`keysFirst`). -/
theorem quiet_client_position (svc : QuicTlsService w) (supported : Supported w svc.k svc.cfg)
    (client : svc.cfg.side = .client) (noZeroRtt : svc.zeroRtt = false) {p : Nat} {c : State}
    (at_ : svc.states[p]? = some c)
    (owes : c.serverFinished = true ∧ c.clientFinished = false) (running : c.failed = false) :
    ∃ events d, EventPath w svc.k svc.cfg c events d ∧
      OwnEvents w svc.k svc.cfg c (svc.events.take p) events ∧
      QuietAfter svc.cfg (svc.events.take p ++ events) d ∧
      d.clientFinished = true ∧ d.failed = false ∧
      ∀ pre l m post, events = pre ++ .sent l m :: post → l ≠ .initial →
        ∃ s, QuicEvent.secret l true s ∈ svc.events.take p ++ pre := by
  have kept := svc.kept supported.recordServices p c at_
  have mem : c ∈ svc.states := List.mem_of_getElem? at_
  exact quiet_client_position_of svc supported client at_ owes running
    (kept.noEarly client (svc.noEarlyKeys noZeroRtt c mem).1)

/-- Review 1907, re-confirmed: `FreshState` says nothing about where a share
came from. A share of a group the configuration does not list is "fresh",
and no generated share has such a group (RFC 8446 section 4.2.8). -/
theorem freshState_not_sharesGenerated (k : Crypto) (cfg : Config) (g : UInt16)
    (outside : g ∉ cfg.groups) :
    FreshState ({ localShares := [(g, [])] } : State) ∧
      ¬ SharesGenerated k cfg ({ localShares := [(g, [])] } : State) := by
  refine ⟨⟨0, [(g, [])], 0, by simp [clockLimit], rfl⟩, ?_⟩
  intro generated
  exact outside (generated (g, []) (by simp)).1

/-- RFC 8446 section 4.2.8: a prepared state's shares are ones the engine
generated for configured groups, so a QUIC mode's first state has no share
like the one above. -/
theorem Prepared.sharesGenerated {c : State} (prepared : Prepared w k cfg c) :
    SharesGenerated k cfg c := by
  induction prepared with
  | start => intro p mem; simp [initial] at mem
  | share _ step ih =>
    cases step with
    | share group _ _ configured =>
      intro p mem
      rcases List.mem_append.mp mem with mem | mem
      · exact ih p (List.mem_of_mem_filter mem)
      · rw [List.mem_singleton.mp mem]
        exact ⟨configured, _, rfl⟩
  | tick _ step ih =>
    cases step
    exact ih

/-- Every walk's first state has generated shares (review 1907). -/
theorem QuicTlsService.sharesGenerated (svc : QuicTlsService w) :
    ∃ c, svc.states[0]? = some c ∧ SharesGenerated svc.k svc.cfg c := by
  obtain ⟨c, at0, prepared, _⟩ := svc.fresh
  exact ⟨c, at0, prepared.sharesGenerated⟩

#print axioms QuicTlsService.kept
#print axioms sent_secret_held
#print axioms quiet_client_position
#print axioms quiet_client_position_of
#print axioms freshState_not_sharesGenerated
#print axioms QuicTlsService.sharesGenerated

end

end TlsEngine
