import TlsSentEventsRun

/-! # Where a received message was checked

The receive-side twin of `CommitPoint`. A message the engine took from the
peer was accepted by `ReceiveHandshake` at some state `c'` inside the step
that logged it: the message's order and checks held at `c'`, and `c'`
holds the handshake traffic secrets and the client application traffic
secret of the state before the step. Every message before it in the same
step is not a key-changing one (RFC 8446 section 5.1: such a message ends
its record, `ReceiveHandshake.accept`), and only key-changing messages
change those secrets. So the secret a received Finished was checked
against is the one in `r.states m` for the step `m` that logged it, which
is what `KeysAgree.peerHandshake` and `KeysAgree.peerApplication` equate
with `env.keys`.
-/

namespace TlsEngine

section Receive

variable {w : Codec} {k : Crypto} {cfg : Config}

/-- What holds at the state `c'` that accepted the peer's message `e`, for
a step that started in state `c`. -/
structure ReceivePoint (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (e : Tls.HandshakeEvent) (c' : State) : Prop where
  event : e = messageEvent cfg.side.peer e.body
  order : (nextPhase w c' cfg.side.peer e.body).isSome
  checked : Good (handshakeChecks w k cfg c' cfg.side.peer e.body)
  serverSecret : c'.serverHandshakeSecret = c.serverHandshakeSecret
  clientSecret : c'.clientHandshakeSecret = c.clientHandshakeSecret
  applicationSecret : c'.clientApplicationSecret = c.clientApplicationSecret

theorem ReceivePoint.since {c d c' : State} {e : Tls.HandshakeEvent}
    (point : ReceivePoint w k cfg d e c')
    (same : d.serverHandshakeSecret = c.serverHandshakeSecret ∧
      d.clientHandshakeSecret = c.clientHandshakeSecret ∧
      d.clientApplicationSecret = c.clientApplicationSecret) :
    ReceivePoint w k cfg c e c' :=
  { point with
    serverSecret := point.serverSecret.trans same.1
    clientSecret := point.clientSecret.trans same.2.1
    applicationSecret := point.applicationSecret.trans same.2.2 }

theorem AbortL.noEvents {c d : State} {a : UInt8} {effects : List Effect} {obs : List Obs}
    (h : AbortL w k cfg c a d effects obs) : obsEvents obs = [] := by
  cases h <;> rfl

/-- Consuming nothing logs nothing. -/
theorem ConsumeL.empty_noEvents {c d : State} {effects : List Effect} {obs : List Obs} {work : Nat}
    (h : ConsumeL w k cfg c [] d effects obs work) : obsEvents obs = [] := by
  cases h with
  | empty => rfl
  | «prefix» _ _ ne _ => exact absurd rfl ne
  | message _ _ _ _ frame rest _ _ _ _ _ framed =>
    have := framed.four; simp at this
  | malformed _ _ _ _ _ _ _ _ _ abort => exact abort.noEvents
  | unknown _ _ _ _ _ _ _ _ _ abort => exact abort.noEvents
  | rejected _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.noEvents
  | boundary _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.noEvents
  | optional _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.noEvents

/-- Each message a record's handshake bytes complete was accepted at a
`ReceivePoint` for the state the bytes reached. -/
theorem ConsumeL.receiveAt {c d : State} {bytes : Bytes} {effects : List Effect}
    {obs : List Obs} {work : Nat} (h : ConsumeL w k cfg c bytes d effects obs work) :
    ∀ (j : Nat) (e : Tls.HandshakeEvent), (obsEvents obs)[j]? = some e →
      ∃ c', ReceivePoint w k cfg c e c' := by
  induction h with
  | empty => intro j e at_; simp [obsEvents] at at_
  | «prefix» => intro j e at_; simp [obsEvents] at at_
  | message c d _ bytes frame rest m first tail obs work framed decoded received consumed ih =>
    intro j e at_
    rw [obsEvents_append, committed_events] at at_
    cases received with
    | accept phase order checked ends =>
      cases j with
      | zero =>
        simp only [List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at at_
        subst at_
        exact ⟨c, rfl, by simp [messageEvent, order], checked, rfl, rfl, rfl⟩
      | succ j =>
        simp only [List.singleton_append, List.getElem?_cons_succ] at at_
        cases nb : boundaryMessage m with
        | true =>
          rw [ends nb] at consumed
          rw [consumed.empty_noEvents] at at_
          simp at at_
        | false =>
          obtain ⟨c', point⟩ := ih j e at_
          have keep := commit_handshakeSecrets (w := w) (k := k) (cfg := cfg) (c := c)
            (s := cfg.side.peer) (phase := phase) nb
          exact ⟨c', point.since ⟨keep.1, keep.2, commit_clientApplicationSecret nb⟩⟩
  | malformed _ _ _ _ _ _ _ _ _ abort => intro j e at_; rw [abort.noEvents] at at_; simp at at_
  | unknown _ _ _ _ _ _ _ _ _ abort => intro j e at_; rw [abort.noEvents] at at_; simp at at_
  | rejected _ _ _ _ _ _ _ _ _ _ _ _ abort =>
    intro j e at_; rw [abort.noEvents] at at_; simp at at_
  | boundary _ _ _ _ _ _ _ _ _ _ _ _ abort =>
    intro j e at_; rw [abort.noEvents] at at_; simp at at_
  | optional _ _ _ _ _ _ _ _ _ _ _ _ abort =>
    intro j e at_; rw [abort.noEvents] at at_; simp at at_

theorem DeliverL.receiveAt {c d : State} {kind : UInt8} {bytes : Bytes} {effects : List Effect}
    {obs : List Obs} (h : DeliverL w k cfg c kind bytes d effects obs) :
    ∀ (j : Nat) (e : Tls.HandshakeEvent), (obsEvents obs)[j]? = some e →
      ∃ c', ReceivePoint w k cfg c e c' := by
  cases h with
  | handshake _ _ _ _ _ _ _ consumed => exact consumed.receiveAt
  | rejected _ _ _ _ _ _ _ _ abort => intro j e at_; rw [abort.noEvents] at at_; simp at at_
  | _ => intro j e at_; simp [obsEvents] at at_

theorem bumpRead_secrets (c : State) :
    (bumpRead cfg { c with earlySkipEnded := true }).serverHandshakeSecret = c.serverHandshakeSecret ∧
    (bumpRead cfg { c with earlySkipEnded := true }).clientHandshakeSecret = c.clientHandshakeSecret ∧
    (bumpRead cfg { c with earlySkipEnded := true }).clientApplicationSecret =
      c.clientApplicationSecret := by
  unfold bumpRead; split <;> exact ⟨rfl, rfl, rfl⟩

theorem ReceiveRecordL.receiveAt {c d : State} {r : TLSPlaintext} {effects : List Effect}
    {obs : List Obs} (h : ReceiveRecordL w k cfg c r d effects obs) :
    ∀ (j : Nat) (e : Tls.HandshakeEvent), (obsEvents obs)[j]? = some e →
      ∃ c', ReceivePoint w k cfg c e c' := by
  cases h with
  | plain _ _ _ _ _ _ _ delivered => exact delivered.receiveAt
  | encrypted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ delivered =>
    intro j e at_
    obtain ⟨c', point⟩ := delivered.receiveAt j e at_
    exact ⟨c', point.since (bumpRead_secrets c)⟩
  | handshakeAlert _ _ _ _ _ _ _ _ _ _ _ _ _ _ delivered =>
    intro j e at_
    obtain ⟨c', point⟩ := delivered.receiveAt j e at_
    exact ⟨c', point.since ⟨rfl, rfl, rfl⟩⟩
  | ccs => intro j e at_; simp [obsEvents] at at_
  | skip => intro j e at_; simp [obsEvents] at at_
  | badHeader _ _ _ _ _ _ _ abort => intro j e at_; rw [abort.noEvents] at at_; simp at at_
  | badMac _ _ _ _ _ _ _ _ _ _ _ _ abort =>
    intro j e at_; rw [abort.noEvents] at at_; simp at at_
  | badHandshakeAlert _ _ _ _ _ _ _ _ _ _ _ _ _ abort =>
    intro j e at_; rw [abort.noEvents] at at_; simp at at_
  | badInner _ _ _ _ _ _ _ _ _ _ _ _ abort =>
    intro j e at_; rw [abort.noEvents] at at_; simp at at_
  | skipExceeded _ _ _ _ _ _ _ _ abort =>
    intro j e at_; rw [abort.noEvents] at at_; simp at at_
  | exhausted _ _ _ _ _ abort => intro j e at_; rw [abort.noEvents] at at_; simp at at_

/-- A message a step logged from the peer was accepted at a `ReceivePoint`
for the step's first state. -/
theorem StepL.receiveAt {c d : State} {input : Input} {effects : List Effect} {obs : List Obs}
    (step : StepL w k cfg c input d effects obs) {j : Nat} {e : Tls.HandshakeEvent}
    (at_ : (obsEvents obs)[j]? = some e) (peer : e.fromServer = !fromServerOf cfg) :
    ∃ c', ReceivePoint w k cfg c e c' := by
  have mem : e ∈ obsEvents obs := List.mem_of_getElem? at_
  have notOwn : e.fromServer ≠ fromServerOf cfg := by
    rw [peer]; cases fromServerOf cfg <;> decide
  have own : ∀ m : Body, (messageEvent cfg.side m).fromServer = fromServerOf cfg := fun m => by
    simp [messageEvent, fromServerOf]
  cases step with
  | receive _ _ _ _ _ _ _ _ _ received => exact received.receiveAt j e at_
  | malformedRecord _ _ _ _ _ _ _ _ _ abort => rw [abort.noEvents] at mem; cases mem
  | abortNegotiation _ _ _ _ _ _ abort => rw [abort.noEvents] at mem; cases mem
  | internalFailure _ _ _ _ abort => rw [abort.noEvents] at mem; cases mem
  | invalidSelectedBinder _ _ _ _ _ _ _ _ _ _ _ _ _ abort => rw [abort.noEvents] at mem; cases mem
  | invalidSelectedBinderFlight _ _ _ _ _ _ _ _ _ _ _ _ _ abort =>
    rw [abort.noEvents] at mem; cases mem
  | send =>
    rw [committed_events, List.mem_singleton] at mem
    exact absurd (by rw [mem]; exact own _) notOwn
  | sendFlight _ _ _ _ _ _ _ _ _ flight _ =>
    rw [flight.events, List.mem_map] at mem
    obtain ⟨x, _, rfl⟩ := mem
    exact absurd (own x) notOwn
  | tick =>
    unfold tickObs at mem
    simp [obsEvents] at mem
  | transportFailure =>
    split at mem <;> simp [obsEvents] at mem
  | _ => simp [obsEvents] at mem

/-- A peer message at offset `j` of step `m`'s events was accepted at a
`ReceivePoint` for the state before step `m`. -/
theorem LabeledRun.receiveAt (r : LabeledRun w k cfg) {m j : Nat} {e : Tls.HandshakeEvent}
    (at_ : (obsEvents (r.labels m))[j]? = some e) (peer : e.fromServer = !fromServerOf cfg) :
    ∃ c', ReceivePoint w k cfg (r.states m) e c' :=
  (r.labeled m).receiveAt at_ peer

/-- RFC 8446 sections 4.4.4 and 7.1: a peer Finished at index `i` of the
log, logged by step `m`, was checked at a state whose handshake traffic
secrets and client application traffic secret are those of `r.states m`.
These are the secrets `KeysAgree.peerHandshake` and
`KeysAgree.peerApplication` read. -/
theorem LabeledRun.peerFinishedAt (r : LabeledRun w k cfg) {n m i : Nat} {v : Bytes}
    (lt : m < n) (le : (hist (r.trace m)).length ≤ i) (lt' : i < (hist (r.trace (m + 1))).length)
    (at_ : (hist (r.trace n))[i]? = some ⟨!fromServerOf cfg, .finished v⟩) :
    ∃ c', (nextPhase w c' cfg.side.peer (.finished v)).isSome ∧
      Good (handshakeChecks w k cfg c' cfg.side.peer (.finished v)) ∧
      handshakeSecretOf c' cfg.side.peer = handshakeSecretOf (r.states m) cfg.side.peer ∧
      c'.clientApplicationSecret = (r.states m).clientApplicationSecret := by
  have succ : hist (r.trace (m + 1)) = hist (r.trace m) ++ obsEvents (r.labels m) := by
    rw [r.trace_succ, hist_pushAll]
  have pre : hist (r.trace m) ++ obsEvents (r.labels m) <+: hist (r.trace n) :=
    succ ▸ r.hist_prefix (by omega)
  have jlt : i - (hist (r.trace m)).length < (obsEvents (r.labels m)).length := by
    rw [succ, List.length_append] at lt'; omega
  have atM : (obsEvents (r.labels m))[i - (hist (r.trace m)).length]? =
      some ⟨!fromServerOf cfg, .finished v⟩ := by
    obtain ⟨t, ht⟩ := pre
    rw [← ht, List.getElem?_append_left (by rw [List.length_append]; omega),
      List.getElem?_append_right le] at at_
    exact at_
  obtain ⟨c', point⟩ := r.receiveAt atM rfl
  refine ⟨c', point.order, point.checked, ?_, point.applicationSecret⟩
  unfold handshakeSecretOf
  split
  · exact point.serverSecret
  · exact point.clientSecret

/-- Every index of the log before step `n` was added by one step before `n`. -/
theorem LabeledRun.stepOf (r : LabeledRun w k cfg) {i : Nat} :
    ∀ {n : Nat}, i < (hist (r.trace n)).length →
      ∃ m, m < n ∧ (hist (r.trace m)).length ≤ i ∧ i < (hist (r.trace (m + 1))).length
  | 0, lt => by simp [LabeledRun.trace, hist, Tls.runtimeHistory] at lt
  | n + 1, lt => by
    by_cases before : i < (hist (r.trace n)).length
    · obtain ⟨m, mlt, le, lt'⟩ := r.stepOf before
      exact ⟨m, by omega, le, lt'⟩
    · exact ⟨n, by omega, by omega, lt⟩

/-- A run whose state at `n` is running and past the server's Finished has
the server's Finished in its log. -/
theorem LabeledRun.serverFinished_mem (r : LabeledRun w k cfg) {n : Nat}
    (running : (r.states n).failed = false) (past : finishedStage (stageOf (r.states n)) = true) :
    ∃ (i : Nat) (v : Bytes), (hist (r.trace n))[i]? = some ⟨true, .finished v⟩ := by
  have count := (r.historyProgress n running).serverFinishedCount
  change _ = (if finishedStage (stageOf (r.states n)) then 1 else 0) at count
  rw [past] at count
  obtain ⟨x, mem⟩ := List.exists_mem_of_length_pos (by simp at count; omega :
    0 < ((hist (r.trace n)).filter ServerFinishedEvent).length)
  obtain ⟨mem, isFin⟩ := List.mem_filter.mp mem
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨fs, body⟩ := x
  cases fs <;> cases body <;> simp [ServerFinishedEvent] at isFin
  exact ⟨i, _, at_⟩

/-- RFC 8446 section 4.4.4: a running state whose log holds a client
Finished is connected. -/
theorem LabeledRun.clientFinished_connected (r : LabeledRun w k cfg) {n i : Nat} {v : Bytes}
    (running : (r.states n).failed = false)
    (at_ : (hist (r.trace n))[i]? = some ⟨false, .finished v⟩) :
    (r.states n).phase = .connected :=
  (stageOf_connected _).mp
    ((r.historyProgress n running).mainComplete_iff.mp ⟨_, List.mem_of_getElem? at_, rfl, rfl⟩)

/-- The step `m` that logged a client Finished at index `i` ends in a
connected state, if it ends running. -/
theorem LabeledRun.clientFinishedStep (r : LabeledRun w k cfg) {n m i : Nat} {v : Bytes}
    (lt : m < n) (lt' : i < (hist (r.trace (m + 1))).length)
    (at_ : (hist (r.trace n))[i]? = some ⟨false, .finished v⟩)
    (running : (r.states (m + 1)).failed = false) :
    (r.states (m + 1)).phase = .connected := by
  obtain ⟨t, ht⟩ := r.hist_prefix (show m + 1 ≤ n by omega) (m := m + 1)
  rw [← ht, List.getElem?_append_left lt'] at at_
  exact r.clientFinished_connected running at_

/-- A body of the Finished type is a Finished. -/
theorem _root_.Tls.Body.finished_of_msgType {b : Tls.Body} (h : b.msgType = Tls.HsType.finished) :
    ∃ v, b = .finished v := by
  cases b
  case finished v => exact ⟨v, rfl⟩
  all_goals (exfalso; simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.serverHello,
    Tls.HsType.newSessionTicket, Tls.HsType.endOfEarlyData, Tls.HsType.encryptedExtensions,
    Tls.HsType.certificate, Tls.HsType.certificateRequest, Tls.HsType.certificateVerify,
    Tls.HsType.finished, Tls.HsType.keyUpdate] at h)

/-- RFC 8446 section 4.4.4: a complete history holds the client's main
Finished, the first client Finished, with none before it. -/
theorem _root_.Tls.MainComplete.first {history : List Tls.HandshakeEvent}
    (done : Tls.MainComplete history) :
    ∃ (i : Nat) (v : Bytes), history[i]? = some ⟨false, .finished v⟩ ∧
      ¬ Tls.MainComplete (history.take i) := by
  classical
  have ex : ∃ i : Nat, ∃ v : Bytes,
      history[i]? = some (⟨false, .finished v⟩ : Tls.HandshakeEvent) := by
    obtain ⟨e, mem, client, fin⟩ := done
    obtain ⟨v, body⟩ := Tls.Body.finished_of_msgType fin
    obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨fs, b⟩ := e
    simp only at client body
    subst client body
    exact ⟨i, v, at_⟩
  obtain ⟨v, at_⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, v, at_, ?_⟩
  intro done
  obtain ⟨e, mem, client, fin⟩ := done
  obtain ⟨w, body⟩ := Tls.Body.finished_of_msgType fin
  obtain ⟨j, atj⟩ := List.mem_iff_getElem?.mp mem
  have jlt : j < Nat.find ex := by
    have := (List.getElem?_eq_some_iff.mp atj).1
    simp only [List.length_take] at this
    omega
  rw [List.getElem?_take_of_lt jlt] at atj
  obtain ⟨fs, b⟩ := e
  simp only at client body
  subst client body
  exact Nat.find_min ex jlt ⟨w, atj⟩

/-- The outstanding contexts a post-handshake Finished leaves behind. -/
theorem post_outstanding {p : Tls.PostAuth} {o1 o2 : List Bytes}
    (h1 : p = .gotCertificate o1 false ∨ p = .gotVerify o1)
    (h2 : p = .gotCertificate o2 false ∨ p = .gotVerify o2) : o1 = o2 := by
  rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> cases h <;> rfl

/-- RFC 8446 section 4: each message has one successor progress. -/
theorem _root_.Tls.HandshakeProgress.Next.unique {s a b : Tls.HandshakeProgress}
    {e : Tls.HandshakeEvent} (h1 : s.Next e a) (h2 : s.Next e b) : a = b := by
  cases h1 <;> cases h2 <;> simp_all <;>
    first
    | (apply Bool.eq_iff_iff.mpr; simp_all)
    | exact post_outstanding (by assumption) (by assumption)

/-- A history replays to one progress. -/
theorem _root_.Tls.HandshakeHistory.inv {history : List Tls.HandshakeEvent}
    {s : Tls.HandshakeProgress} (replay : Tls.HandshakeHistory history s) :
    (history = [] ∧ s = {}) ∨ ∃ before b e, history = before ++ [e] ∧
      Tls.HandshakeHistory before b ∧ b.Next e s := by
  cases replay with
  | start => exact Or.inl ⟨rfl, rfl⟩
  | step history b _ e replay next => exact Or.inr ⟨history, b, e, rfl, replay, next⟩

/-- RFC 8446 section 4: the progress a history replays to is unique. -/
theorem _root_.Tls.HandshakeHistory.unique {history : List Tls.HandshakeEvent}
    {s t : Tls.HandshakeProgress} (h1 : Tls.HandshakeHistory history s)
    (h2 : Tls.HandshakeHistory history t) : s = t := by
  induction h1 generalizing t with
  | start =>
    rcases h2.inv with ⟨_, rfl⟩ | ⟨before, b, e, eq, _, _⟩
    · rfl
    · simp at eq
  | step history s next e _ step ih =>
    rcases h2.inv with ⟨eq, _⟩ | ⟨before, b, e', eq, replay, step'⟩
    · simp at eq
    · obtain ⟨rfl, same⟩ := List.append_inj' eq rfl
      simp only [List.cons.injEq, and_true] at same
      subst same
      obtain rfl := ih replay
      exact step.unique step'

#print axioms LabeledRun.receiveAt
#print axioms LabeledRun.peerFinishedAt
#print axioms Tls.HandshakeHistory.unique
#print axioms LabeledRun.clientFinishedStep
#print axioms Tls.MainComplete.first

end Receive

end TlsEngine
