import TlsClientHello

/-! # Every ClientHello an engine run sends meets the protocol's sender rules

Spec done check 2, the ClientHello case of `Tls.SentHandshakeEventOk`
(RFC 8446 sections 4.1.2 and 4.1.4). Which rule applies is read from the
message history: with no HelloRetryRequest in the history the hello must
meet `Tls.ClientHelloOk`, and after one it must meet
`Tls.SecondClientHelloOk`.

`LabeledRun.firstClientHelloOk` reads "no earlier hello, no retry" off the
history: a replayed history has retried exactly when it holds a
HelloRetryRequest (`Tls.HandshakeHistory.retried`), and the engine's
progress records its retry (`progressOf`).
-/

namespace TlsEngine

/-! ## A retry in the history -/

theorem historyRetry_snoc (history : List Tls.HandshakeEvent) (e : Tls.HandshakeEvent) :
    Tls.historyRetry (history ++ [e]) =
      (Tls.historyRetry history).or (match e.fromServer, e.body with
        | true, .serverHello sh => if sh.random = Tls.helloRetryRequestRandom then some sh else none
        | _, _ => none) := by
  unfold Tls.historyRetry Tls.historyServerHellos
  rw [List.filterMap_append, List.find?_append]
  obtain ⟨fs, body⟩ := e
  cases fs <;> cases body <;> simp

/-- RFC 8446 section 4.1.4: a replayed history has retried exactly when it
holds a HelloRetryRequest. -/
theorem _root_.Tls.HandshakeHistory.retried {history : List Tls.HandshakeEvent}
    {s : Tls.HandshakeProgress} (replay : Tls.HandshakeHistory history s) :
    s.retried = (Tls.historyRetry history).isSome := by
  induction replay with
  | start => rfl
  | step history s next e _ step ih =>
    rw [historyRetry_snoc]
    cases step with
    | retry sh _ notRetried isRetry =>
      rw [notRetried] at ih
      have none_ : Tls.historyRetry history = none := Option.not_isSome_iff_eq_none.mp (by simp [← ih])
      simp only [Tls.ServerHello.IsRetry] at isRetry
      simp [none_, isRetry]
    | serverHello sh _ _ notRetry _ =>
      simp only [Tls.ServerHello.IsRetry] at notRetry
      simp [notRetry, ih]
    | clientHello => simpa using ih
    | encryptedExtensions => simpa using ih
    | request => simpa using ih
    | serverCertificate => simpa using ih
    | serverVerify => simpa using ih
    | serverFinished => simpa using ih
    | endOfEarlyData => simpa using ih
    | clientCertificate => simpa using ih
    | clientVerify => simpa using ih
    | clientFinished => simpa using ih
    | ticket => simpa using ih
    | serverKeyUpdate => simpa using ih
    | clientKeyUpdate => simpa using ih
    | postRequest => simpa using ih
    | postCertificate => simpa using ih
    | postVerify => simpa using ih
    | postFinished => simpa using ih

/-- A running engine whose history holds no HelloRetryRequest has no saved
retry. -/
theorem Replays.noRetry {c : State} {tr : List Tls.RuntimeStep} (rep : Replays c tr)
    (running : c.failed = false) (none_ : Tls.historyRetry (hist tr) = none) : c.retry = none := by
  have := ((rep.2 running).1).retried
  rw [none_] at this
  simpa [progressOf] using this

/-! ## Every state of a run generated its key shares -/

/-- RFC 8446 section 4.2.8: every state of a run holds key shares generated
from seed material, for configured groups. -/
theorem Run.sharesGenerated {w : Codec} {k : Crypto} {cfg : Config} (r : Run w k cfg) (n : Nat) :
    SharesGenerated k cfg (r.states n) := by
  have both : ∀ n, Inv k cfg (r.states n) ∧ Generated k (r.states n) := by
    intro n
    induction n with
    | zero => rw [r.initial]; exact ⟨Inv.start k cfg _, fun _ h => by cases h⟩
    | succ n ih => exact ⟨ih.1.step (r.step n), ih.2.step (r.step n)⟩
  obtain ⟨⟨_, _, bounded⟩, g⟩ := both n
  obtain ⟨_, _, _, _, _, _, _, groups, _⟩ := bounded
  exact fun p hp => ⟨groups p hp, g p hp⟩

/-! ## The first ClientHello -/

/-- Spec done check 2, the first-ClientHello case of
`Tls.SentHandshakeEventOk` (RFC 8446 sections 4.1.2 and 4.2): when step `n`
of a run sends a ClientHello and the history before it holds no
HelloRetryRequest, that hello meets `Tls.ClientHelloOk` for the policy of
the configuration at the time it is sent. Nothing about the state is
assumed: that it is the first hello and that no retry is saved both follow
from the history. -/
theorem LabeledRun.firstClientHelloOk {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) (pskLimits : PskLimits cfg) {n : Nat} {ch : ClientHello}
    (input : r.inputs n = .send (.clientHello ch))
    (noRetry : Tls.historyRetry (hist (r.trace n)) = none) :
    Tls.ClientHelloOk (senderPolicy w k cfg r.supported.records (r.states n).nowMs (some ch)) ch := by
  have step : Step w k cfg (r.states n) (.send (.clientHello ch)) (r.states (n + 1)) (r.effects n) :=
    input ▸ r.step n
  have agree := r.agree pskLimits n
  have rep := r.replays n
  have shares := r.sharesGenerated n
  generalize r.states (n + 1) = d at step
  generalize r.effects n = effects at step
  cases step with
  | send _ _ _ _ running _ _ order checked sent encodable _ =>
    have run := agree.running running
    have none_ := rep.noRetry running noRetry
    have first : (r.states n).firstHello = none := by
      rcases (nextPhase_clientHello order).2.1 with start | retry
      · exact run.startPhase start
      · have := run.retryPhase retry
        rw [none_] at this
        cases this
    exact SentHello.clientHelloOk r.supported shares first none_ checked sent encodable

#print axioms LabeledRun.firstClientHelloOk

/-- The hypotheses of `LabeledRun.firstClientHelloOk` are met: step 1 of
the accepted client handshake of `HandshakeExample` sends its ClientHello,
after a history with no HelloRetryRequest. -/
theorem HandshakeExample.firstClientHelloOk :
    ∃ r : LabeledRun HandshakeExample.codec HandshakeExample.crypto HandshakeExample.config,
      r.toRun = HandshakeExample.acceptedRun ∧
      r.inputs 1 = .send (.clientHello HandshakeExample.clientHello) ∧
      Tls.historyRetry (hist (r.trace 1)) = none ∧
      Tls.ClientHelloOk (senderPolicy HandshakeExample.codec HandshakeExample.crypto
        HandshakeExample.config r.supported.records (r.states 1).nowMs
        (some HandshakeExample.clientHello)) HandshakeExample.clientHello := by
  obtain ⟨r, hr⟩ := HandshakeExample.acceptedRun.labeled
  have limits : PskLimits HandshakeExample.config := fun p m => by
    simp [HandshakeExample.config] at m
  have in0 : r.inputs 0 = .prepareShare 29 := congrArg (fun x => x.inputs 0) hr
  have in1 : r.inputs 1 = .send (.clientHello HandshakeExample.clientHello) :=
    congrArg (fun x => x.inputs 1) hr
  have step0 := r.labeled 0
  rw [in0] at step0
  have none_ : Tls.historyRetry (hist (r.trace 1)) = none := by
    simp only [LabeledRun.trace, hist_pushAll, step0.prepareShare_obs]
    simp [hist, Tls.runtimeHistory, obsEvents, Tls.historyRetry, Tls.historyServerHellos]
  exact ⟨r, hr, in1, none_, r.firstClientHelloOk limits in1 none_⟩

#print axioms HandshakeExample.firstClientHelloOk

end TlsEngine
