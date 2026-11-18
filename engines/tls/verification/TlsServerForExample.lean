import TlsServerFor
import TlsEnvironmentExample

/-! # The server events with one policy per ClientHello, on example runs

`LabeledRun.serverHelloEventOk` and `LabeledRun.encryptedExtensionsEventOk`
are met by concrete server runs: `serverRun` answers the example ClientHello
with a HelloRetryRequest, and `helloRun` answers it with a ServerHello and
then EncryptedExtensions. On `helloRun` the `Bound` conjuncts hold in the
concrete `helloEnvironment`.
-/

namespace TlsEngine

/-- A server step asked to send a HelloRetryRequest logs it: the binder
abort is only for a ServerHello that is not a retry. -/
theorem StepL.retryAnswers {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {effects : List Effect} {obs : List Obs} {hrr : ServerHello}
    (step : StepL w k cfg c (.send (.serverHello hrr)) d effects obs)
    (server : cfg.side = .server) (isRetry : hrr.random = w.retryRandom) :
    (⟨true, .serverHello hrr⟩ : Tls.HandshakeEvent) ∈ obsEvents obs := by
  cases step with
  | send =>
    rw [committed_events, server, messageEvent_server]
    exact List.mem_singleton_self _
  | invalidSelectedBinder _ _ _ _ _ _ _ _ notRetry => exact absurd isRetry notRetry

namespace HandshakeExample

noncomputable section

/-- The hypotheses of `LabeledRun.serverHelloEventOk` are met by a
HelloRetryRequest: step 1 of a labeling of `serverRun` logs `retryRequest`,
which answers the example ClientHello under the policy `r.serverFor` gives
the history's retry flag. -/
theorem serverRun_serverHelloEventOk :
    ∃ r : LabeledRun retryCodec crypto serverConfig,
      r.toRun = serverRun ∧ r.Answers 1 retryRequest ∧
      ∃ ch, (Tls.historyClientHellos (hist (r.trace 1))).getLast? = some ch ∧
        (∀ env, EngineEnvironment retryCodec crypto serverConfig env →
          (r.serverFor (Tls.historyRetry (hist (r.trace 1))).isSome).Bound env
            (hist (r.trace 1)) ch) ∧
        retryRequest.IsRetry ∧
        Tls.ServerReplyOk (r.serverFor (Tls.historyRetry (hist (r.trace 1))).isSome)
          (Tls.historyRetry (hist (r.trace 1))) ch (.retry retryRequest) := by
  obtain ⟨r, hr⟩ := serverRun.labeled
  have limits : PskLimits serverConfig := fun p m => by simp [serverConfig, config] at m
  have input : r.inputs 1 = .send (.serverHello retryRequest) := congrArg (fun x => x.inputs 1) hr
  have step := r.labeled 1
  rw [input] at step
  have a : r.Answers 1 retryRequest := step.retryAnswers rfl rfl
  obtain ⟨ch, last, bound, reply⟩ := r.serverHelloEventOk limits rfl a
  rcases reply with ⟨isRetry, ok⟩ | ⟨notRetry, _⟩
  · exact ⟨r, hr, a, ch, last, bound, isRetry, ok⟩
  · exact absurd rfl notRetry

#print axioms serverRun_serverHelloEventOk

/-- The hypotheses of `LabeledRun.serverHelloEventOk` and
`LabeledRun.encryptedExtensionsEventOk` are met by a ServerHello and its
EncryptedExtensions: in a labeling of `helloRun`, an earlier step `m` logs a
ServerHello `sh` that is not a retry, and step 3 sends `serverExtensions`.
The histories at `m` and at 3 hold the same retry, so both events are
answers to the same ClientHello under one policy, bound to the history in
`helloEnvironment`. -/
theorem helloRun_serverForEvents :
    ∃ r : LabeledRun retryCodec crypto serverConfig,
      r.toRun = helloRun ∧ r.inputs 3 = .send (.encryptedExtensions serverExtensions) ∧
      ∃ m sh ch, m < 3 ∧ r.Answers m sh ∧ ¬ sh.IsRetry ∧
        Tls.historyRetry (hist (r.trace 3)) = Tls.historyRetry (hist (r.trace m)) ∧
        (Tls.historyClientHellos (hist (r.trace m))).getLast? = some ch ∧
        (r.serverFor (Tls.historyRetry (hist (r.trace m))).isSome).Bound helloEnvironment
          (hist (r.trace m)) ch ∧
        (∃ ee, Tls.ServerReplyOk (r.serverFor (Tls.historyRetry (hist (r.trace m))).isSome)
          (Tls.historyRetry (hist (r.trace m))) ch (.hello sh ee)) ∧
        (Tls.historyClientHellos (hist (r.trace 3))).getLast? = some ch ∧
        (Tls.historyServerHellos (hist (r.trace 3))).getLast? = some sh ∧
        (r.serverFor (Tls.historyRetry (hist (r.trace 3))).isSome).Bound helloEnvironment
          (hist (r.trace 3)) ch ∧
        Tls.ServerReplyOk (r.serverFor (Tls.historyRetry (hist (r.trace 3))).isSome)
          (Tls.historyRetry (hist (r.trace 3))) ch (.hello sh serverExtensions) := by
  obtain ⟨r, hr⟩ := helloRun.labeled
  have limits : PskLimits serverConfig := fun p m => by simp [serverConfig, config] at m
  have input : r.inputs 3 = .send (.encryptedExtensions serverExtensions) :=
    congrArg (fun x => x.inputs 3) hr
  obtain ⟨m, sh, ch, lt, _, a, lastM, last3, lastSh3, notRetry, _, _⟩ :=
    r.encryptedExtensionsReplyOk limits (Or.inl input)
  obtain ⟨running, _⟩ := (r.step 3).encryptedExtensionsChecked (Or.inl input)
    (fun f => ((r.replays 3).2 f).2.1)
  have flag := r.answer_retry_stable rfl a lt notRetry running
  obtain ⟨ch1, lastM1, boundM, replyM⟩ := r.serverHelloEventOk limits rfl a
  obtain ⟨ch2, sh2, last2, lastSh2, _, bound, reply⟩ :=
    r.encryptedExtensionsEventOk limits (Or.inl input)
  have e1 : ch1 = ch := Option.some.inj (lastM1.symm.trans lastM)
  have e2 : ch2 = ch := Option.some.inj (last2.symm.trans last3)
  have e3 : sh2 = sh := Option.some.inj (lastSh2.symm.trans lastSh3)
  rw [e1] at boundM replyM
  rw [e2, e3] at reply
  rw [e2] at bound
  rcases replyM with ⟨isRetry, _⟩ | ⟨_, hello⟩
  · exact absurd isRetry notRetry
  · exact ⟨r, hr, input, m, sh, ch, lt, a, notRetry, flag, lastM, boundM _ helloEnvironment_agrees,
      hello, last3, lastSh3, bound _ helloEnvironment_agrees, reply⟩

#print axioms helloRun_serverForEvents

end

end HandshakeExample

end TlsEngine
