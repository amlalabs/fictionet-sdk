import TlsTranscriptHistory
import TlsSentEvents

/-! # The Finished case of `Tls.SentHandshakeEventOk`

RFC 8446 section 4.4.4: a Finished carries
`HMAC(finished_key, Transcript-Hash(Handshake Context, Certificate*, CertificateVerify*))`,
where `finished_key` comes from the Base Key of the section 4.4 table: the
sender's handshake traffic secret in the main handshake.

The protocol reads the Finished's context off the message log
(`Tls.HandshakeReceiver.finished` and `Tls.AuthContext.Bound`); the engine
checks the Finished it sends against its own transcript and secret. Three
facts join the two:

* the state that committed a message of a local flight still holds the
  handshake secrets of the step's first state (only the last message of a
  flight can change keys), and its transcript is the protocol transcript of
  the log before the message (`CommitPoint`, `LabeledRun.commitAt`);
* the hash is the final ServerHello's (`TranscriptHeld`);
* the environment's hash functions are the crypto services
  (`EngineEnvironment`).

The handshake secrets themselves come from the key schedule (section 7.1),
which the protocol takes as an input (`Tls.HandshakeEnvironment.keys`). The
theorem holds for every environment whose secret for the sender is the one
the engine held when it sent the Finished.
-/

namespace TlsEngine

/-! ## Protocol facts -/

/-- Sections 2 and 4.4.1: a replayed log that is not empty starts its main
transcript with the client's ClientHello. -/
theorem _root_.Tls.HandshakeHistory.mainHead {h : List Tls.HandshakeEvent}
    {s : Tls.HandshakeProgress} (hh : Tls.HandshakeHistory h s) (nonempty : h ≠ []) :
    ((Tls.historyMessages (Tls.mainHistory h)).map (·.msgType)).head? =
      some Tls.HsType.clientHello := by
  cases h with
  | nil => exact absurd rfl nonempty
  | cons e rest =>
    obtain ⟨ch, rfl⟩ := hh.head (e := e) rfl
    simp [Tls.mainHistory, Tls.historyMessages, Tls.HandshakeEvent.message, Tls.Body.msgType,
      Tls.HsType.clientHello, Tls.HsType.keyUpdate, Tls.HsType.newSessionTicket,
      Tls.HsType.finished]

/-- Section 4.4.1: the main transcript of a replayed log whose messages all
fit the 24-bit length field is a `Tls.AuthContext.Ordered` main context. -/
theorem _root_.Tls.HandshakeHistory.mainOrdered {h : List Tls.HandshakeEvent}
    {s : Tls.HandshakeProgress} (hh : Tls.HandshakeHistory h s) (nonempty : h ≠ [])
    (fits : ∀ e ∈ h, e.body.enc.length < 2 ^ 24) :
    (Tls.AuthContext.main (Tls.historyMessages (Tls.mainHistory h))).Ordered := by
  obtain ⟨k, _, sub⟩ := hh.ordered
  refine ⟨sub.trans (List.take_sublist _ _), hh.mainHead nonempty, ?_⟩
  intro x hx
  simp only [Tls.historyMessages, List.mem_map] at hx
  obtain ⟨e, he, rfl⟩ := hx
  exact fits e (mainHistory_subset h e he)

/-! ## The state that committed a local message -/

section Commit

variable {w : Codec} {k : Crypto} {cfg : Config}

/-- Section 5.1: a message that is not a key-change boundary keeps both
handshake traffic secrets. -/
theorem commit_handshakeSecrets {c : State} {s : Side} {m : Body} {phase : Phase}
    (nb : boundaryMessage m = false) :
    (commitMessage w k cfg c s m phase).serverHandshakeSecret = c.serverHandshakeSecret ∧
      (commitMessage w k cfg c s m phase).clientHandshakeSecret = c.clientHandshakeSecret := by
  rw [commitMessage_proj State.serverHandshakeSecret (fun _ _ => rfl) (fun _ _ _ => rfl),
    commitMessage_proj State.clientHandshakeSecret (fun _ _ => rfl) (fun _ _ _ => rfl)]
  cases m <;> simp only [boundaryMessage, Bool.true_eq_false] at nb <;>
    simp only [applyMessage, startResponse] <;> (repeat' split) <;> simp

/-- What holds at the state `c'` that committed the local message `e`, for
a step that started in state `c`: the log `history` before the message
replays to the state's progress, the transcript invariant holds, the
message passed its order, checks and sender checks, and the state holds
the handshake traffic secrets of `c`. -/
structure CommitPoint (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (history : List Tls.HandshakeEvent) (e : Tls.HandshakeEvent) (c' : State) : Prop where
  replays : Tls.HandshakeHistory history (progressOf c')
  transcript : TranscriptHeld k c' history
  running : c'.failed = false
  event : e = messageEvent cfg.side e.body
  order : (nextPhase w c' cfg.side e.body).isSome
  checked : Good (handshakeChecks w k cfg c' cfg.side e.body)
  sender : SenderChecks w k cfg c'.nowMs c' cfg.side e.body
  encodable : w.encodable e.body
  serverSecret : c'.serverHandshakeSecret = c.serverHandshakeSecret
  clientSecret : c'.clientHandshakeSecret = c.clientHandshakeSecret

theorem CommitPoint.here {c : State} {m : Body} {phase : Phase} {tr : List Tls.RuntimeStep}
    (rep : Replays w cfg c tr) (inv : TranscriptHeld k c (hist tr)) (running : c.failed = false)
    (order : nextPhase w c cfg.side m = some phase) (checked : Good (handshakeChecks w k cfg c cfg.side m))
    (sent : SenderChecks w k cfg c.nowMs c cfg.side m) (enc : w.encodable m) :
    CommitPoint w k cfg c (hist tr) (messageEvent cfg.side m) c :=
  ⟨(rep.2 running).1, inv, running, rfl, by simp [messageEvent, order], checked, sent, enc, rfl, rfl⟩

theorem obsEvents_append (xs ys : List Obs) : obsEvents (xs ++ ys) = obsEvents xs ++ obsEvents ys := by
  unfold obsEvents
  rw [List.filterMap_append]

/-- Every message of a local flight was committed at a `CommitPoint`: the
log before it is the log before the flight plus the flight's earlier
messages, and only the flight's last message may change keys, so the
handshake secrets are those of the flight's first state. -/
theorem LocalFlightL.commitAt {c d : State} {messages : List Body} {effects : List Effect}
    {obs : List Obs} (flight : LocalFlightL w k cfg c messages d effects obs)
    {tr : List Tls.RuntimeStep} (ext : CodecExtensions w)
    (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom)
    (rep : Replays w cfg c tr) (inv : TranscriptHeld k c (hist tr)) (running : c.failed = false)
    (snap : List Bytes) {j : Nat} {e : Tls.HandshakeEvent} (at_ : (obsEvents obs)[j]? = some e) :
    ∃ c', CommitPoint w k cfg c (hist tr ++ (obsEvents obs).take j) e c' := by
  induction flight generalizing tr j with
  | last c m phase order checked sent enc =>
    rw [committed_events] at at_ ⊢
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at at_
      subst at_
      exact ⟨c, by simpa using CommitPoint.here rep inv running order checked sent enc⟩
    | succ j => simp at at_
  | more c d m rest phase effects obs nb order checked sent enc _ ih =>
    rw [obsEvents_append, committed_events] at at_ ⊢
    cases j with
    | zero =>
      simp only [List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at at_
      subst at_
      exact ⟨c, by simpa using CommitPoint.here rep inv running order checked sent enc⟩
    | succ j =>
      simp only [List.singleton_append, List.getElem?_cons_succ] at at_
      obtain ⟨c', cp⟩ := ih (rep.commit ext retryRandom running order checked snap)
        (inv.committed retryRandom rep running order checked enc snap)
        (by rw [commit_failed]; exact running) at_
      rw [hist_pushAll, committed_events] at cp
      have keep := commit_handshakeSecrets (w := w) (k := k) (cfg := cfg) (c := c) (s := cfg.side)
        (phase := phase) nb
      refine ⟨c', ?_⟩
      simpa [List.take_succ_cons] using
        ({ cp with serverSecret := cp.serverSecret.trans keep.1,
                   clientSecret := cp.clientSecret.trans keep.2 } :
          CommitPoint w k cfg c (hist tr ++ [messageEvent cfg.side m] ++ (obsEvents obs).take j) e c')

/-- A message a step logged as this endpoint's own was committed at a
`CommitPoint` for the step's first state. -/
theorem StepL.commitAt {c d : State} {input : Input} {effects : List Effect} {obs : List Obs}
    (step : StepL w k cfg c input d effects obs) {tr : List Tls.RuntimeStep}
    (ext : CodecExtensions w) (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom)
    (rep : Replays w cfg c tr) (inv : TranscriptHeld k c (hist tr)) (snap : List Bytes)
    {j : Nat} {e : Tls.HandshakeEvent} (at_ : (obsEvents obs)[j]? = some e)
    (own : e.fromServer = fromServerOf cfg) :
    ∃ c', CommitPoint w k cfg c (hist tr ++ (obsEvents obs).take j) e c' := by
  have mem : e ∈ obsEvents obs := List.mem_of_getElem? at_
  have notPeer : ∀ obs' : List Obs, (∀ o ∈ obs', o.FromPeer cfg) → e ∉ obsEvents obs' := by
    intro obs' peer mem'
    have := peer _ (obsEvents_mem mem')
    simp only [Obs.FromPeer, own] at this
    cases h : fromServerOf cfg <;> simp [h] at this
  rcases step.peer_or_sends with peer | ⟨m, rfl, rfl⟩ | ⟨messages, planned, semantic, rfl, flight⟩
  · exact absurd mem (notPeer obs peer)
  · cases step with
    | send _ _ _ _ running _ _ order checked senderOk encodable _ =>
      rw [committed_events] at at_ ⊢
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at at_
        subst at_
        exact ⟨c, by simpa using CommitPoint.here rep inv running order checked senderOk encodable⟩
      | succ j => simp at at_
    | invalidSelectedBinder _ _ _ _ _ _ _ _ _ _ _ _ _ abort =>
      exact absurd mem (notPeer _ abort.fromPeer)
  · cases step with
    | sendFlight _ _ _ _ _ _ running _ _ _ _ =>
      exact flight.commitAt ext retryRandom rep inv running snap at_

end Commit

/-- An own message at offset `j` of step `m`'s events was committed at a
`CommitPoint` for the state before step `m`. -/
theorem LabeledRun.commitAt {w : Codec} {k : Crypto} {cfg : Config} (r : LabeledRun w k cfg)
    {m j : Nat} {e : Tls.HandshakeEvent} (at_ : (obsEvents (r.labels m))[j]? = some e)
    (own : e.fromServer = fromServerOf cfg) :
    ∃ c', CommitPoint w k cfg (r.states m) (hist (r.trace m) ++ (obsEvents (r.labels m)).take j) e c' :=
  (r.labeled m).commitAt r.supported.codecExtensions r.supported.retryRandom (r.replays m)
    (r.transcriptHeld m) [] at_ own

/-- The log before an event that step `m` added at offset `j` is the log
before step `m` plus step `m`'s events before it. -/
theorem take_of_eventStep {before events later : List Tls.HandshakeEvent} {i : Nat}
    (le : before.length ≤ i) (lt : i - before.length < events.length)
    (pre : before ++ events <+: later) :
    later.take i = before ++ events.take (i - before.length) := by
  obtain ⟨rest, hrest⟩ := pre
  rw [← hrest, List.take_append_of_le_length (by simp; omega), List.take_append,
    List.take_of_length_le le]

/-- One step logs each index of the log: the step whose log grows past
index `i` is unique. -/
theorem LabeledRun.logStep_unique {w : Codec} {k : Crypto} {cfg : Config} (r : LabeledRun w k cfg)
    {m m' i : Nat} (le : (hist (r.trace m)).length ≤ i) (lt : i < (hist (r.trace (m + 1))).length)
    (le' : (hist (r.trace m')).length ≤ i) (lt' : i < (hist (r.trace (m' + 1))).length) :
    m = m' := by
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · have := (r.hist_prefix (m := m + 1) (n := m') (by omega)).length_le
    omega
  · have := (r.hist_prefix (m := m' + 1) (n := m) (by omega)).length_le
    omega

/-! ## The main-handshake Finished -/

/-- The sender's handshake traffic secret: the Base Key of its main
Finished (RFC 8446 section 4.4 table). -/
def handshakeSecretOf (c : State) (side : Side) : Bytes :=
  if side = .server then c.serverHandshakeSecret else c.clientHandshakeSecret

/-- The same secret in the protocol's key inputs. -/
def baseHandshakeKey (keys : Tls.BaseKeys) (side : Side) : Bytes :=
  if side = .server then keys.serverHandshake else keys.clientHandshake

/-- Spec done check 2, the Finished case of `Tls.SentHandshakeEventOk` for
the main handshake (RFC 8446 sections 4.4, 4.4.1 and 4.4.4): a Finished
this endpoint logged at index `i`, before the main handshake is complete,
was added by an earlier step `m`. In every handshake environment that
agrees with the engine and whose handshake traffic secret for this side is
the one the engine held before step `m`, there is a Finished context bound
to the log before the Finished, and the Finished carries exactly the
verify_data it fixes. -/
theorem LabeledRun.finishedEventOk {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) {n i : Nat} {v : Bytes}
    (at_ : (hist (r.trace n))[i]? = some ⟨fromServerOf cfg, .finished v⟩)
    (main : ¬ Tls.MainComplete ((hist (r.trace n)).take i)) :
    ∃ m, m < n ∧ (hist (r.trace m)).length ≤ i ∧ i < (hist (r.trace (m + 1))).length ∧
      ∀ env : Tls.HandshakeEnvironment, EngineEnvironment w k cfg env →
        baseHandshakeKey env.keys cfg.side = handshakeSecretOf (r.states m) cfg.side →
        ∃ ctx, (Tls.HandshakeReceiver.finished ctx).Bound env ((hist (r.trace n)).take i)
            (fromServerOf cfg) ∧ Tls.FinishedOk ctx v := by
  obtain ⟨m, lt, le, atM, pre⟩ := r.eventStep at_
  have jlt : i - (hist (r.trace m)).length < (obsEvents (r.labels m)).length :=
    (List.getElem?_eq_some_iff.mp atM).1
  have succ : hist (r.trace (m + 1)) = hist (r.trace m) ++ obsEvents (r.labels m) := by
    rw [r.trace_succ, hist_pushAll]
  refine ⟨m, lt, le, by rw [succ, List.length_append]; omega, fun env agrees key => ?_⟩
  obtain ⟨c', cp⟩ := r.commitAt atM rfl
  rw [← take_of_eventStep le jlt pre] at cp
  -- The log before the Finished.
  generalize hH : (hist (r.trace n)).take i = H at cp main ⊢
  obtain ⟨tx, _, _, helloNone, held, fits, resp⟩ := cp.transcript cp.running
  -- The Finished's phase: not connected, past the hellos.
  obtain ⟨phase, order⟩ := Option.isSome_iff_exists.mp cp.order
  have notConn : c'.phase ≠ .connected := by
    intro conn
    apply main
    rw [cp.replays.mainComplete_iff]
    exact (stageOf_connected c').mpr conn
  have pastHello : ¬ (c'.phase = .start ∨ c'.phase = .retryHello ∨ c'.phase = .answerHello) := by
    rcases nextPhase_finished order with ⟨_, p | p, _⟩ | ⟨_, ⟨p | p, _⟩ | ⟨p, _⟩⟩ <;>
      simp [p] at notConn ⊢
  obtain ⟨sh, saved⟩ := Option.ne_none_iff_exists'.mp (fun none_ => pastHello (helloNone.mpr none_))
  obtain ⟨notRetry, shMem, info, suite, hash⟩ := held sh saved
  have nonempty : H ≠ [] := by
    rintro rfl
    simp [Tls.historyServerHellos] at shMem
  have services := r.supported.records
  -- The engine's checks of its own Finished.
  have checked : Good (handshakeChecks w k cfg c' cfg.side (.finished v)) := cp.checked
  have len : v.length = c'.hash.length :=
    checked_of checked (p := v.length = c'.hash.length) (a := 50) (by simp [messageChecks])
  have value : v = finished w k c'.hash (finishedBase c' cfg.side) (authenticationTranscript c') :=
    checked_of checked (a := 51) (by simp [messageChecks])
  refine ⟨Tls.FinishedCtx.mk (fromServerOf cfg) c'.hash (env.hashFns c'.hash) (env.hashFnsValid _)
    env.keys (Tls.historyKeyUpdates false H) (.main (Tls.historyMessages (Tls.mainHistory H)))
    (cp.replays.mainOrdered nonempty fits), ⟨rfl, ?_, rfl, rfl, rfl, Or.inl ⟨main, rfl⟩⟩,
    len, ?_⟩
  · exact ⟨sh, shMem, notRetry, by rw [hash]; exact services.suiteHash _ _ suite⟩
  · refine value.trans ?_
    have base : finishedBase c' cfg.side = Tls.baseKeyFor env.keys (fromServerOf cfg)
        (Tls.historyKeyUpdates false H) (.main (Tls.historyMessages (Tls.mainHistory H))) := by
      have own := key
      unfold baseHandshakeKey handshakeSecretOf at own
      unfold finishedBase Tls.baseKeyFor fromServerOf
      simp only [notConn, ite_false]
      cases hs : cfg.side <;> simp only [hs, reduceCtorEq, ite_false, ite_true, decide_true,
        decide_false] at own ⊢
      · rw [own, cp.clientSecret]
      · rw [own, cp.serverSecret]
    have auth : authenticationTranscript c' = c'.transcript := by
      simp [authenticationTranscript, resp notConn]
    simp only [Tls.FinishedCtx.expected, Tls.verifyData, Tls.finishedKey, Tls.transcriptHash,
      agrees.hashFns, finished, base, auth, tx, text, Tls.AuthContext.msgs]

#print axioms LabeledRun.finishedEventOk

end TlsEngine
