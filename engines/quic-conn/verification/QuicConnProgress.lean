import QuicConnEngineSpec

/-!
# QUIC connection: no deadlock (spec done check 4)

`Step` appends its effects to the caller's output queue, so the connection
holds no output of its own to drain. What has to hold is that every state the
connection can reach, other than the discarded state `closed` (RFC 9000
section 10.2, which has no transitions by design: `closed_no_step`), takes
every input the network, the peer and the clock can produce:

* a clock tick (`clock_total`) and a buffer event;
* a UDP datagram's byte count from any source address;
* any decoded packet, valid or not: it is dropped, counted as a failed
  authentication, recognized as a duplicate, discarded, processed frame by
  frame, or answered with a connection error (`packet_total`);
* any datagram tail offered as a stateless reset;
* any Version Negotiation packet and any Retry packet;
* any ICMP Packet Too Big report IP passes up (`mtu_total`).

Spec fix made for this check: `Step` had no transition for an ICMP report
(`Event.mtu`) once the connection was closing or draining, so a network
input that can arrive in a reachable state was refused. `Step.retiredMtu`
drops it (RFC 9000 sections 10.2 and 14.2.1).

The packet case needs one fact about reachable states: the connection stops
buffering CRYPTO data only after the handshake (RFC 9000 section 7.5,
`reachable_discarding`). Without it a CRYPTO frame during the handshake of a
connection that had stopped buffering would have no outcome.
-/

namespace QuicConnSpec

open QuicSpec

/-- The states a connection can be in: any state reached from a valid start by
any transitions, whatever the peer, TLS, the application and recovery do. -/
inductive Reachable : Machine → Prop where
  | start {role : Role} {aead : Aead} {config : Local} {localId original peer token : List UInt8}
      {address : Address} {validatedToken : Bool}
      (valid : LocalValid config) (choice : InitialChoice role localId original peer)
      -- Engine choice (RFC 9000 sections 8.1.2, 8.1.3 and 14.1): a client starts with
      -- a token an Initial packet can carry; section 8.1.3 lets it leave a stored
      -- token unused.
      (fits : role = .client → InitialTokenFits localId token) :
      Reachable (initial role aead config localId original peer token address validatedToken)
  | step {s t : Machine} {ev : Event} {out : List Effect}
      (r : Reachable s) (h : Step s ev out t) : Reachable t

/-- RFC 9000 section 7.5: CRYPTO data is discarded only once the handshake is over. -/
def DiscardingAfterHandshake (s : Machine) : Prop :=
  s.cryptoDiscarding = true → s.phase ≠ .handshaking

/-! ## Frames keep the facts that totality reads -/

/-- Processing one frame keeps the role, leaves the phase or moves it to
confirmed or draining, and starts discarding CRYPTO data only after the
handshake. -/
theorem frame_step_core {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (h : FrameStep s p f out t) :
    t.role = s.role ∧ (t.phase = s.phase ∨ t.phase = .confirmed ∨ t.phase = .draining) ∧
      (t.cryptoDiscarding = s.cryptoDiscarding ∨
        (s.phase ≠ .handshaking ∧ t.phase = s.phase)) := by
  cases h <;> first
    | exact ⟨rfl, .inl rfl, .inl rfl⟩
    | exact ⟨rfl, .inl rfl, .inr ⟨by assumption, rfl⟩⟩
    | exact ⟨rfl, .inr (.inl rfl), .inl rfl⟩
    | exact ⟨rfl, .inr (.inr rfl), .inl rfl⟩

theorem frame_step_discarding {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (h : FrameStep s p f out t) (inv : DiscardingAfterHandshake s) :
    DiscardingAfterHandshake t := by
  obtain ⟨-, phase, discarding⟩ := frame_step_core h
  intro on
  rcases discarding with same | ⟨after, kept⟩
  · rw [same] at on
    have before := inv on
    rcases phase with same | confirmed | draining
    · rw [same]; exact before
    · rw [confirmed]; simp
    · rw [draining]; simp
  · rw [kept]; exact after

theorem frames_discarding {s t : Machine} {p : Packet} {fs : List Frame} {out : List Effect}
    (h : Frames s p fs (.ok out t)) (inv : DiscardingAfterHandshake s) :
    DiscardingAfterHandshake t := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; exact inv
  | stop => cases result; exact inv
  | cons _ frame _ ih =>
      cases result
      exact ih (frame_step_discarding frame inv) rfl
  | later => cases result
  | fail => cases result

/-! ## Sending, acknowledgement and loss do not touch them -/

theorem send_frames_core (address : Address) (s : Machine) (frames : List Frame) :
    (frames.foldl (sendFrameState address) s).phase = s.phase ∧
      (frames.foldl (sendFrameState address) s).cryptoDiscarding = s.cryptoDiscarding := by
  induction frames generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons frame frames ih =>
      have h := ih (sendFrameState address s frame)
      cases frame <;> simpa [List.foldl_cons, sendFrameState] using h

theorem record_send_core {s : Machine} {space : Space} {number bytes : Nat} {header : Header}
    {frames : List Frame} :
    (recordSend s space number bytes header frames).phase = s.phase ∧
      (recordSend s space number bytes header frames).cryptoDiscarding = s.cryptoDiscarding := by
  have base := send_frames_core header.address s frames
  simp only [recordSend]
  split <;> exact base

theorem acknowledge_core (s : Machine) (space : Space) (frames : List Frame) :
    (acknowledge s space frames).phase = s.phase ∧
      (acknowledge s space frames).cryptoDiscarding = s.cryptoDiscarding := by
  unfold acknowledge
  induction frames generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons frame frames ih =>
      have h := ih (acknowledgeFrame s space frame)
      cases frame <;> simpa [List.foldl_cons, acknowledgeFrame] using h

theorem lose_core (s : Machine) (record : Sent) :
    (lose s record).phase = s.phase ∧ (lose s record).cryptoDiscarding = s.cryptoDiscarding := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons frame frames ih =>
      have h := ih (loseFrame s frame)
      cases frame <;> simpa [List.foldl_cons, loseFrame] using h

/-- Every transition keeps `DiscardingAfterHandshake`. -/
theorem step_discarding {s t : Machine} {ev : Event} {out : List Effect}
    (h : Step s ev out t) (inv : DiscardingAfterHandshake s) : DiscardingAfterHandshake t := by
  cases h
  case receive frames _ _ =>
    have target := frames_discarding frames (show DiscardingAfterHandshake (applyGeneration _ _) by
      unfold applyGeneration
      split
      · exact inv
      · split <;> exact inv)
    simp only [creditNew, observePath]
    split <;> exact target
  case send =>
    intro on
    rw [record_send_core.2] at on
    rw [record_send_core.1]
    exact inv on
  case acked =>
    intro on
    rw [(acknowledge_core _ _ _).2] at on
    rw [(acknowledge_core _ _ _).1]
    exact inv on
  case lost =>
    intro on
    rw [(lose_core _ _).2] at on
    rw [(lose_core _ _).1]
    exact inv on
  all_goals
    first
      | exact inv
      | (intro _; simp [closing, draining, silence, discard]; done)
      | (intro on; simp_all [DiscardingAfterHandshake, closing, draining, silence, discard,
          recordFailure, expirePaths]; done)

theorem initial_discarding (role : Role) (aead : Aead) (config : Local)
    (localId original peer token : List UInt8) (address : Address) (validatedToken : Bool) :
    DiscardingAfterHandshake
      (initial role aead config localId original peer token address validatedToken) := by
  intro on
  simp [initial] at on

/-- In every reachable state, CRYPTO data is discarded only after the handshake. -/
theorem reachable_discarding {s : Machine} (r : Reachable s) : DiscardingAfterHandshake s := by
  induction r with
  | start => exact initial_discarding _ _ _ _ _ _ _ _ _
  | step _ h ih => exact step_discarding h ih

/-! ## Every frame has an outcome -/

theorem peer_server {role : Role} (h : role.peer = .server) : role = .client := by
  cases role
  · rfl
  · cases h

/-- RFC 9002 section 5.3: the estimator takes any sample. -/
theorem rtt_update_total (rtt : Rtt) (space : Space) (sample delay maxAckDelay : Nat)
    (confirmed : Bool) : ∃ next, RttUpdate rtt space sample delay maxAckDelay confirmed next := by
  cases sampled : rtt.sampled with
  | false => exact ⟨_, .first sampled⟩
  | true => exact ⟨_, .later (ignoreInitial := false) sampled (by simp) rfl⟩

/-- RFC 9002 Appendix A.7: every ACK frame has a sender state after it. -/
theorem ack_recovery_total (s : Machine) (space : Space) (ranges : List (Nat × Nat))
    (ackTime delay : Nat) :
    ∃ rtt count armed, AckRecovery s space ranges ackTime delay rtt count armed := by
  classical
  have estimate : ∃ rtt, (∃ sample, RttSample s space ranges ackTime sample ∧
        RttUpdate s.rtt space sample delay (peerMaxAckDelay s) (decide (s.phase = .confirmed)) rtt) ∨
      ((¬ ∃ sample, RttSample s space ranges ackTime sample) ∧ rtt = s.rtt) := by
    by_cases h : ∃ sample, RttSample s space ranges ackTime sample
    · obtain ⟨sample, hs⟩ := h
      obtain ⟨next, up⟩ := rtt_update_total s.rtt space sample delay (peerMaxAckDelay s)
        (decide (s.phase = .confirmed))
      exact ⟨next, .inl ⟨sample, hs, up⟩⟩
    · exact ⟨s.rtt, .inr ⟨h, rfl⟩⟩
  obtain ⟨rtt, est⟩ := estimate
  by_cases newly : NewlyAcked s space ranges
  · by_cases v : PeerValidated s ∨ space = .handshake
    · exact ⟨rtt, 0, s.now, est, .inl ⟨newly, rfl, .inl ⟨v, rfl⟩⟩⟩
    · exact ⟨rtt, s.ptoCount, s.now, est, .inl ⟨newly, rfl, .inr ⟨v, rfl⟩⟩⟩
  · exact ⟨rtt, s.ptoCount, s.timerSet, est, .inr ⟨newly, rfl, rfl⟩⟩

/-- A well-formed frame permitted in its packet's space either is processed
or is a frame error. -/
theorem frame_total (s : Machine) (p : Packet) (f : Frame) (live : Live s.phase)
    (level : p.space = .application → s.phase ≠ .handshaking)
    (discarding : DiscardingAfterHandshake s)
    (encoded : WellFormedFrame f) (allowed : FrameAllowed s.role.peer p.space f) :
    (∃ out t, FrameStep s p f out t) ∨ ∃ error, FrameFail s p f error := by
  classical
  have complete : p.space = .application → s.phase = .active ∨ s.phase = .confirmed := by
    intro application
    have notHandshaking := level application
    rcases live with h | h | h
    · exact absurd h notHandshaking
    · exact .inl h
    · exact .inr h
  cases f with
  | padding => exact .inl ⟨_, _, .padding⟩
  | ping => exact .inl ⟨_, _, .ping⟩
  | ack largest delay first ranges ecn =>
    obtain ⟨-, -, valid, -⟩ := encoded
    by_cases sent : ∀ n, Covers (AckIntervals largest first ranges) n → n < s.next p.space
    · obtain ⟨rtt, count, armed, recovery⟩ := ack_recovery_total s p.space
        (AckIntervals largest first ranges) (AckTime s p)
        (delay * 2^((s.parameters.map (·.ackDelayExponent)).getD 3) / 1000)
      exact .inl ⟨_, _, .ack rfl valid sent recovery⟩
    · refine .inr ⟨_, .ackUnsent rfl valid ?_⟩
      obtain ⟨n, missing⟩ := Classical.not_forall.mp sent
      obtain ⟨covered, absent⟩ := Classical.not_imp.mp missing
      exact ⟨n, covered, Nat.le_of_not_lt absent⟩
  | crypto offset data =>
    by_cases old : p.space.rank < s.tlsReadLevel.rank ∧ s.receiveHigh p.space < offset + data.length
    · exact .inr ⟨_, .oldLevel old.1 old.2⟩
    · have oldLevel : p.space.rank < s.tlsReadLevel.rank →
          offset + data.length ≤ s.receiveHigh p.space := by
        intro lower
        exact Nat.le_of_not_lt (fun beyond => old ⟨lower, beyond⟩)
      by_cases keep : s.cryptoDiscarding = false
      · by_cases full : BeyondWindow (s.crypto p.space) offset data ∨
            CryptoFull s.config.cryptoBuffer (s.crypto p.space) offset data
        · exact .inr ⟨_, .crypto full keep⟩
        · have room : ¬ CryptoFull s.config.cryptoBuffer (s.crypto p.space) offset data :=
            fun h => full (.inr h)
          obtain ⟨target, insert, fits⟩ : ∃ t, Insert (s.crypto p.space) offset data t ∧
              CryptoRoom s.config.cryptoBuffer t := by
            apply Classical.byContradiction
            intro none
            exact room (fun t insert fits => none ⟨t, insert, fits⟩)
          exact .inl ⟨_, _, .crypto keep insert fits oldLevel⟩
      · have on : s.cryptoDiscarding = true := by
          cases value : s.cryptoDiscarding with
          | false => exact absurd value keep
          | true => rfl
        exact .inl ⟨_, _, .cryptoDiscard (discarding on) (.inl on) oldLevel⟩
  | newToken token =>
    have client := peer_server allowed.2
    by_cases empty : token = []
    · subst empty
      exact .inr ⟨_, .emptyToken client⟩
    · exact .inl ⟨_, _, .newToken client empty⟩
  | newConnectionId seq retire cid token =>
    by_cases zero : s.peerId = []
    · exact .inr ⟨_, .idZero zero⟩
    · by_cases limit : ActivePeerCount (addPeerId s seq retire cid token) ≤ s.config.activeIdLimit
      · by_cases backlog : RetireBacklog (addPeerId s seq retire cid token) ≤ 2 * s.config.activeIdLimit
        · exact .inl ⟨_, _, .newConnectionId zero limit backlog⟩
        · exact .inr ⟨_, .retireBacklog (Nat.lt_of_not_le backlog)⟩
      · exact .inr ⟨_, .idLimit (Nat.lt_of_not_le limit)⟩
  | retireConnectionId seq =>
    by_cases zero : s.localId = []
    · exact .inr ⟨_, .retireZero zero⟩
    · by_cases issued : seq < s.localSentBound
      · exact .inl ⟨_, _, .retireConnectionId zero issued⟩
      · exact .inr ⟨_, .retireUnsent (Nat.le_of_not_lt issued)⟩
  | pathChallenge data => exact .inl ⟨_, _, .pathChallenge⟩
  | pathResponse data =>
    by_cases matched : ∃ a, (a, data) ∈ s.challenges
    · obtain ⟨address, sent⟩ := matched
      refine .inl ⟨_, _, .pathValidated (address := address)
        (reset := decide ((address = s.peerAddress ∨ s.preferredTarget = some address) ∧
          address ≠ s.lastValidated ∧ address.host ≠ s.lastValidated.host)) sent ?_⟩
      constructor
      · intro current changed host
        exact decide_eq_true ⟨current, changed, host⟩
      · intro chosen
        have facts := of_decide_eq_true chosen
        exact ⟨facts.1, facts.2.1⟩
    · exact .inl ⟨_, _, .pathResponse (fun a member => matched ⟨a, member⟩)⟩
  | connectionCloseQuic error frameType reason =>
    exact .inl ⟨_, _, .transportClose (period := 3 * s.pto) (response := none) (Nat.le_refl _)⟩
  | connectionCloseApp code reason =>
    exact .inl ⟨_, _, .applicationClose (period := 3 * s.pto) (response := none) allowed
      (Nat.le_refl _)⟩
  | handshakeDone => exact .inl ⟨_, _, .handshakeDone (peer_server allowed.2) (complete allowed.1)⟩
  | resetStream id error size => exact .inl ⟨_, _, .stream trivial (complete allowed)⟩
  | stopSending id error => exact .inl ⟨_, _, .stream trivial (complete allowed)⟩
  | stream id offset data fin => exact .inl ⟨_, _, .stream trivial (complete allowed)⟩
  | maxData maximum => exact .inl ⟨_, _, .stream trivial (complete allowed)⟩
  | maxStreamData id maximum => exact .inl ⟨_, _, .stream trivial (complete allowed)⟩
  | maxStreams dir maximum => exact .inl ⟨_, _, .stream trivial (complete allowed)⟩
  | dataBlocked maximum => exact .inl ⟨_, _, .stream trivial (complete allowed)⟩
  | streamDataBlocked id maximum => exact .inl ⟨_, _, .stream trivial (complete allowed)⟩
  | streamsBlocked dir maximum => exact .inl ⟨_, _, .stream trivial (complete allowed)⟩
  | unknown kind => exact absurd encoded (fun h => h)

/-- A list of well-formed, permitted frames always has an outcome: processed
to the end, stopped by a close, or ended by a frame error. -/
theorem frames_total (p : Packet) : ∀ (fs : List Frame) (s : Machine), s.phase ≠ .closed →
    (p.space = .application → s.phase ≠ .handshaking) → DiscardingAfterHandshake s →
    (∀ f ∈ fs, WellFormedFrame f) → (∀ f ∈ fs, FrameAllowed s.role.peer p.space f) →
    ∃ outcome, Frames s p fs outcome := by
  intro fs
  induction fs with
  | nil => exact fun s _ _ _ _ _ => ⟨.ok [] s, .nil⟩
  | cons f fs ih =>
    intro s retained level discarding encoded allowed
    by_cases live : Live s.phase
    · rcases frame_total s p f live level discarding (encoded f (by simp))
          (allowed f (by simp)) with ⟨out, middle, frame⟩ | ⟨error, bad⟩
      · obtain ⟨role, phase, _⟩ := frame_step_core frame
        have retained' : middle.phase ≠ .closed := by
          rcases phase with same | confirmed | draining
          · rw [same]; exact retained
          · rw [confirmed]; simp
          · rw [draining]; simp
        have level' : p.space = .application → middle.phase ≠ .handshaking := by
          intro application
          rcases phase with same | confirmed | draining
          · rw [same]; exact level application
          · rw [confirmed]; simp
          · rw [draining]; simp
        obtain ⟨outcome, rest⟩ := ih middle retained' level' (frame_step_discarding frame discarding)
          (fun g member => encoded g (by simp [member]))
          (fun g member => by rw [role]; exact allowed g (by simp [member]))
        cases outcome with
        | ok tail target => exact ⟨_, .cons live frame rest⟩
        | error error => exact ⟨_, .later live frame rest⟩
      · exact ⟨_, .fail live bad⟩
    · have retiring : Retiring s.phase := by
        cases phase : s.phase <;> simp_all [Live, Retiring]
      exact ⟨_, .stop retiring⟩

/-! ## Every packet has an outcome -/

/-- Spec done check 4, the packet input: a connection that has not been
discarded takes every decoded packet. -/
theorem packet_total (s : Machine) (p : Packet) (retained : s.phase ≠ .closed)
    (discarding : DiscardingAfterHandshake s) : ∃ out t, Step s (.packet p) out t := by
  classical
  by_cases live : Live s.phase
  · by_cases routable : Routable s p
    · have lead : p.destinationId = p.leadId := routable.2.2.2.2.1
      have level : p.space = .application → s.phase ≠ .handshaking :=
        routable.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      by_cases authentic : p.authenticated = true
      · by_cases reserved : p.reservedZero = true
        · by_cases ordered : OldKeysAfterNew s p
          · exact ⟨_, _, .badPacket (period := 3 * s.pto) live routable authentic
              (.inr (.inr ordered)) (.inl (.oldKeys ordered)) (Nat.le_refl _)⟩
          · by_cases fresh : Fresh s p
            · by_cases wrong : ∃ error, PacketError s p error
              · obtain ⟨error, bad⟩ := wrong
                exact ⟨_, _, .badPacket (period := 3 * s.pto) live routable authentic
                  (.inl fresh) (.inl bad) (Nat.le_refl _)⟩
              · have nonempty : p.frames ≠ [] := fun empty => wrong ⟨_, .empty empty⟩
                have encoded : ∀ f ∈ p.frames, WellFormedFrame f := fun f member =>
                  Classical.byContradiction fun bad => wrong ⟨_, .encoding member bad⟩
                have allowed : ∀ f ∈ p.frames, FrameAllowed s.role.peer p.space f :=
                  fun f member => Classical.byContradiction fun bad =>
                    wrong ⟨_, .wrongLevel member (encoded f member) bad⟩
                have noToken : ¬ ClientToken s p := fun bad => wrong ⟨_, .token bad⟩
                have notSmall : ¬ SmallInitial s p := fun bad => wrong ⟨_, .small bad⟩
                have generation : (applyGeneration s p).phase = s.phase ∧
                    (applyGeneration s p).role = s.role ∧
                    (applyGeneration s p).cryptoDiscarding = s.cryptoDiscarding := by
                  unfold applyGeneration
                  split
                  · exact ⟨rfl, rfl, rfl⟩
                  · split <;> exact ⟨rfl, rfl, rfl⟩
                obtain ⟨outcome, frames⟩ := frames_total p p.frames (applyGeneration s p)
                  (by rw [generation.1]; exact retained)
                  (fun application => by rw [generation.1]; exact level application)
                  (fun on => by
                    rw [generation.2.2] at on
                    rw [generation.1]
                    exact discarding on)
                  encoded (fun f member => by rw [generation.2.1]; exact allowed f member)
                cases outcome with
                | ok out target =>
                  by_cases full : ReceiveFull s p
                  · exact ⟨_, _, .discardPacket live routable authentic fresh (.inl full)⟩
                  · exact ⟨_, _, .receive (validates := false)
                      (migrate := decide (MigrationAllowed s p)) live routable authentic fresh
                      reserved nonempty allowed encoded noToken notSmall ordered lead full frames
                      (fun h => by cases h) decide_eq_true_iff⟩
                | error error =>
                  exact ⟨_, _, .badPacket (period := 3 * s.pto) live routable authentic
                    (.inl fresh) (.inr frames) (Nat.le_refl _)⟩
            · exact ⟨_, _, .duplicate live routable authentic reserved ordered fresh⟩
        · have unset : p.reservedZero = false := by
            cases value : p.reservedZero with
            | false => rfl
            | true => exact absurd value reserved
          exact ⟨_, _, .badPacket (period := 3 * s.pto) live routable authentic
            (.inr (.inl unset)) (.inl (.reserved unset)) (Nat.le_refl _)⟩
      · have failed : p.authenticated = false := by
          cases value : p.authenticated with
          | false => rfl
          | true => exact absurd value authentic
        by_cases exceeded : AuthenticationLimit s
        · exact ⟨_, _, .integrityLimit (period := 3 * s.pto) live routable failed exceeded
            (Nat.le_refl _)⟩
        · exact ⟨_, _, .forged live routable failed exceeded⟩
    · exact ⟨_, _, .drop live routable⟩
  · cases phase : s.phase with
    | closing => exact ⟨_, _, .closingPacket (respond := false) phase⟩
    | draining => exact ⟨_, _, .drainingPacket phase⟩
    | closed => exact absurd phase retained
    | handshaking => exact absurd (.inl phase) live
    | active => exact absurd (.inr (.inl phase)) live
    | confirmed => exact absurd (.inr (.inr phase)) live

/-! ## Every network input has an outcome -/

theorem reset_total (s : Machine) (tail : List UInt8) (source : Address)
    (retained : s.phase ≠ .closed) : ∃ out t, Step s (.reset tail source) out t := by
  classical
  by_cases found : ResetMatches s source tail
  · by_cases receiving : Live s.phase ∨ s.phase = .closing
    · exact ⟨_, _, .reset (period := 3 * s.pto) receiving found (Nat.le_refl _)⟩
    · have draining : s.phase = .draining := by
        cases phase : s.phase <;> simp_all [Live]
      exact ⟨_, _, .noReset retained (.inr draining)⟩
  · exact ⟨_, _, .noReset retained (.inl found)⟩

theorem version_negotiation_total (s : Machine) (versions : List Nat)
    (retained : s.phase ≠ .closed) : ∃ out t, Step s (.versionNegotiation versions) out t := by
  classical
  by_cases ignored : VersionIgnored s versions
  · exact ⟨_, _, .versionDiscard retained ignored⟩
  · exact ⟨_, _, .versionAbandon ignored⟩

theorem retry_total (s : Machine) (peer token : List UInt8) (retained : s.phase ≠ .closed) :
    ∃ out t, Step s (.retry peer token) out t := by
  classical
  by_cases taken : s.role = .client ∧ s.phase = .handshaking ∧ s.retryId = none ∧
      s.authenticated = false ∧ token ≠ [] ∧ peer.length ≤ 20 ∧ peer ≠ s.originalId ∧
      InitialTokenFits s.localId token ∧ s.discarded .initial = false
  · obtain ⟨client, phase, first, before, nonempty, cid, distinct, fits, kept⟩ := taken
    exact ⟨_, _, .retry client phase first before nonempty cid distinct fits kept⟩
  · exact ⟨_, _, .noRetry retained taken⟩

/-- An ICMP report about any address, payload size and quoted packet is taken
in every retained state: applied, ignored (RFC 9000 section 14.2.1), or, once
the connection is closing or draining, dropped (`Step.retiredMtu`). -/
theorem mtu_total (s : Machine) (address : Address) (payload number : Nat) (space : Space)
    (retained : s.phase ≠ .closed) :
    ∃ out t, Step s (.mtu address payload number space) out t := by
  classical
  by_cases live : Live s.phase
  · by_cases bad : payload < 1200 ∨ s.pathMtu address ≤ payload ∨
        (¬ ∃ record, s.sent space number = some record ∧ record.address = address) ∨
        ¬ Known s address
    · exact ⟨_, _, .ignoreMtu live bad⟩
    · have large : ¬ payload < 1200 := fun h => bad (.inl h)
      have smaller : ¬ s.pathMtu address ≤ payload := fun h => bad (.inr (.inl h))
      have quoted : ∃ record, s.sent space number = some record ∧ record.address = address :=
        Classical.byContradiction fun h => bad (.inr (.inr (.inl h)))
      have known : Known s address :=
        Classical.byContradiction fun h => bad (.inr (.inr (.inr h)))
      obtain ⟨record, sent, path⟩ := quoted
      exact ⟨_, _, .mtu live sent path (Nat.le_of_not_lt large) (Nat.lt_of_not_le smaller) known⟩
  · have retiring : Retiring s.phase := by
      cases phase : s.phase <;> simp_all [Live, Retiring]
    exact ⟨_, _, .retiredMtu retiring⟩

/-- Spec done check 4: every reachable state that has not been discarded
takes every input the clock, the network and the peer can produce. -/
theorem reachable_progress {s : Machine} (r : Reachable s) (retained : s.phase ≠ .closed) :
    Step s .buffer [] s ∧
    (∀ now, ∃ out t, Step s (.clock now) out t) ∧
    (∀ bytes source, ∃ out t, Step s (.datagram bytes source) out t) ∧
    (∀ p, ∃ out t, Step s (.packet p) out t) ∧
    (∀ tail source, ∃ out t, Step s (.reset tail source) out t) ∧
    (∀ versions, ∃ out t, Step s (.versionNegotiation versions) out t) ∧
    (∀ peer token, ∃ out t, Step s (.retry peer token) out t) ∧
    (∀ address payload number space, ∃ out t, Step s (.mtu address payload number space) out t) :=
  ⟨.buffer retained,
    fun now => clock_total s now retained,
    fun _ source => by
      by_cases known : Known s source
      · exact ⟨_, _, .datagram retained known⟩
      · by_cases admit : s.role = .server ∧ AtMost (Known s) (s.config.pathLimit - 1)
        · exact ⟨_, _, .datagramNew retained admit.1 known admit.2⟩
        · refine ⟨_, _, .datagramUnknown retained known ?_⟩
          cases role : s.role with
          | client => exact .inl rfl
          | server => exact .inr fun room => admit ⟨role, room⟩,
    fun p => packet_total s p retained (reachable_discarding r),
    fun tail source => reset_total s tail source retained,
    fun versions => version_negotiation_total s versions retained,
    fun peer token => retry_total s peer token retained,
    fun address payload number space => mtu_total s address payload number space retained⟩

/-- A retained reachable state always has a reachable successor one clock
tick later, so no run of a retained connection ends. -/
theorem reachable_clock {s : Machine} (r : Reachable s) (retained : s.phase ≠ .closed)
    (now : Nat) : ∃ out t, Step s (.clock now) out t ∧ Reachable t := by
  obtain ⟨out, t, h⟩ := clock_total s now retained
  exact ⟨out, t, h, .step r h⟩

#print axioms reachable_discarding
#print axioms packet_total
#print axioms reachable_progress
#print axioms reachable_clock

end QuicConnSpec
