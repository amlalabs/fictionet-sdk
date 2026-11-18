import TlsHelloRun

/-! # The engine's HelloRetryRequest meets `Tls.HelloRetryRequestOk`

Spec done check 2, the first step of the server half of
`Tls.SentHandshakeEventOk` (`Tls.ServerReplyOk`, its `.retry` case): a
HelloRetryRequest the engine sends (its message checks and sender checks
hold, and it is encodable) meets the protocol's `Tls.HelloRetryRequestOk`
(RFC 8446 sections 4.1.3, 4.1.4, 4.2, 4.2.1, 4.2.2 and 4.2.8) for any
server policy whose suites and groups include the configuration's.

Not yet covered: the rest of `ServerReplyOk .retry` ("only once", which the
engine's `c.retry = none` check gives, and that no MUST-abort of
`Tls.ServerAbort` applies, which needs the engine's server policy), and the
`.hello` case.
-/

namespace TlsEngine

/-- Spec done check 2, sender side: RFC 8446 sections 4.1.3, 4.1.4, 4.2,
4.2.1, 4.2.2 and 4.2.8. A HelloRetryRequest the engine sends answering the
ClientHello it holds satisfies `Tls.HelloRetryRequestOk`. -/
theorem SentServerHello.helloRetryRequestOk {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {hrr : ServerHello} (supported : Supported w k cfg) (pol : Tls.ServerPolicy)
    (suites : ∀ s ∈ cfg.suites, s ∈ pol.suites) (groups : ∀ g ∈ cfg.groups, g ∈ pol.groups)
    (decodes : ∀ e ∈ (helloOf c).exts, interpreted e.etype = true →
      (w.extension .ch e.etype e.data).isSome)
    (isRetry : hrr.random = w.retryRandom)
    (checked : Good (handshakeChecks w k cfg c .server (.serverHello hrr)))
    (sent : SentServerHello w k cfg c hrr) (encodable : w.encodable (.serverHello hrr)) :
    Tls.HelloRetryRequestOk pol (helloOf c) hrr := by
  have ext := supported.codecExtensions
  have mem : ∀ x, x ∈ commonHelloChecks w k c hrr ++ RetryChecks w k c hrr →
      x ∈ handshakeChecks w k cfg c .server (.serverHello hrr) := by
    intro x hx
    simp only [handshakeChecks, messageChecks, isRetry, ite_true]
    exact List.mem_append_right _ (List.mem_append_left _ hx)
  have fact : ∀ (P : Prop) (a : UInt8),
      (P, a) ∈ commonHelloChecks w k c hrr ++ RetryChecks w k c hrr → P :=
    fun P a h => checked (P, a) (mem _ h)
  have echo := fact (hrr.legacySessionIdEcho = (helloOf c).legacySessionId) 47
    (by simp [commonHelloChecks])
  have suiteIn := fact (hrr.cipherSuite ∈ (helloOf c).cipherSuites) 47
    (by simp [commonHelloChecks])
  have comp := fact (hrr.legacyCompressionMethod = 0) 47 (by simp [commonHelloChecks])
  have has43 := fact (Has hrr.exts 43) 70 (by simp [commonHelloChecks])
  have ver := fact (ExtIs w hrr.exts 43 (.version 0x0304)) 47 (by simp [commonHelloChecks])
  have suiteSome := fact ((k.suite hrr.cipherSuite).isSome) 47 (by simp [commonHelloChecks])
  have nodup := fact ((extTypes hrr.exts).Nodup) 47 (by simp [RetryChecks, extChecks])
  have decHrr := fact (∀ e ∈ hrr.exts, interpreted e.etype = true →
    (w.extension .hrr e.etype e.data).isSome) 50 (by simp [RetryChecks, extChecks])
  have resp := fact (Responses (helloOf c).exts hrr.exts true) 110
    (by simp [RetryChecks, extChecks])
  have change := fact (Has hrr.exts 44 ∨ Has hrr.exts 51) 47 (by simp [RetryChecks, extChecks])
  have sel := fact (∀ g, ExtIs w hrr.exts 51 (.selectedGroup g) →
    grouped w (helloOf c) g ∧ ¬ offered w (helloOf c) g) 47 (by simp [RetryChecks, extChecks])
  obtain ⟨version, suiteCfg, retryPart, extsPart⟩ := sent
  simp only [isRetry, ↓reduceIte] at retryPart
  obtain ⟨info, hinfo⟩ := Option.isSome_iff_exists.mp suiteSome
  refine ⟨by simpa [Tls.Body.syn] using encodable.1, by rw [version]; rfl,
    isRetry.trans supported.retryRandom, echo, suiteIn,
    by rw [supported.records.suiteHash _ _ hinfo]; simp, suites _ suiteCfg, comp, ?_, nodup,
    ExtIs.proto ext ver rfl (fun _ pv => pv.2.2), fun e he => ?_, ?_, fun g hg => ?_⟩
  · -- the extension block is present
    cases hx : hrr.extensions with
    | none => simp [Has, findExt, Tls.ServerHello.exts, hx] at has43
    | some _ => rfl
  · -- only supported_versions, cookie and key_share, each a response or the cookie
    have each := extsPart e he
    simp only [isRetry, ↓reduceIte] at each
    refine ⟨by simpa [Tls.ExtType.supportedVersions, Tls.ExtType.cookie, Tls.ExtType.keyShare]
      using each.1, ?_, each.2⟩
    rcases resp e he with h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · -- the retry asks for a change
    rcases change with h | h
    · exact Or.inr (Or.inl ((has_iff _ _).mp h))
    · exact Or.inl ((has_iff _ _).mp h)
  · -- the selected group: one the client listed, the server supports, and has no share for
    have eg : ExtIs w hrr.exts 51 (.selectedGroup g) :=
      extIs_of_proto ext decHrr rfl Tls.keyShareHRR_prefixFree ExtValue.selectedGroup
        (fun d v pv => by
          cases v <;> simp [ExtValue.Parses] at pv ⊢
          exact pv) hg
    obtain ⟨⟨gs, egs, inGs⟩, notOffered⟩ := sel g eg
    refine ⟨⟨gs, ExtIs.proto ext egs rfl (fun _ pv => pv.2.2), inGs⟩, groups _ (retryPart g eg),
      fun ⟨ks, eks, entry, inKs, isG⟩ => notOffered ⟨ks, shares_of_proto ext decodes eks, entry,
        inKs, isG⟩⟩

#print axioms SentServerHello.helloRetryRequestOk

/-- What a step that sends the HelloRetryRequest `hrr` checked, in the
state before it, whether it goes alone or as a flight of one. (A
non-retry ServerHello with a bad binder makes the step abort instead,
`Step.invalidSelectedBinder`; a HelloRetryRequest never does.) -/
theorem Step.retryChecked {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {i : Input}
    {effects : List Effect} {hrr : ServerHello} (step : Step w k cfg c i d effects)
    (sends : i = .send (.serverHello hrr) ∨ i = .sendFlight [.serverHello hrr])
    (isRetry : hrr.random = w.retryRandom) :
    c.failed = false ∧ (∃ phase, nextPhase w c cfg.side (.serverHello hrr) = some phase) ∧
    Good (handshakeChecks w k cfg c cfg.side (.serverHello hrr)) ∧
    SenderChecks w k cfg c.nowMs c cfg.side (.serverHello hrr) ∧
    w.encodable (.serverHello hrr) := by
  rcases sends with h | h <;> rw [h] at step
  · cases step with
    | send _ _ _ _ running _ _ order checked sent encodable _ =>
      exact ⟨running, ⟨_, order⟩, checked, sent, encodable⟩
    | invalidSelectedBinder _ _ _ _ _ _ _ notRetry => exact absurd isRetry notRetry
  · cases step with
    | sendFlight _ _ _ _ _ running _ _ flight _ =>
      cases flight with
      | last _ _ _ order checked sent encodable => exact ⟨running, ⟨_, order⟩, checked, sent, encodable⟩
      | more _ _ _ _ _ _ _ _ _ _ _ rest => cases rest

/-- Spec done check 2, the HelloRetryRequest case of `Tls.ServerReplyOk` at
run level (RFC 8446 sections 4.1.3, 4.1.4, 4.2, 4.2.1, 4.2.2 and 4.2.8):
when step `n` of a run sends a HelloRetryRequest, the history before it
holds no earlier one, and the HelloRetryRequest meets
`Tls.HelloRetryRequestOk` for the history's last ClientHello. Nothing about
the state is assumed. -/
theorem LabeledRun.helloRetryRequestOk {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) (pskLimits : PskLimits cfg) (pol : Tls.ServerPolicy)
    (suites : ∀ s ∈ cfg.suites, s ∈ pol.suites) (groups : ∀ g ∈ cfg.groups, g ∈ pol.groups)
    {n : Nat} {hrr : ServerHello}
    (input : r.inputs n = .send (.serverHello hrr) ∨ r.inputs n = .sendFlight [.serverHello hrr])
    (isRetry : hrr.random = w.retryRandom) :
    ∃ ch, (Tls.historyClientHellos (hist (r.trace n))).getLast? = some ch ∧
      Tls.historyRetry (hist (r.trace n)) = none ∧ Tls.HelloRetryRequestOk pol ch hrr := by
  obtain ⟨running, ⟨_, order⟩, checked, ⟨sent, _⟩, encodable⟩ := (r.step n).retryChecked input isRetry
  obtain ⟨server, answer, _⟩ := nextPhase_serverHello order
  rw [server] at checked
  have run := (r.agree pskLimits n).running running
  obtain ⟨ch, hello⟩ := Option.isSome_iff_exists.mp
    (run.helloPhase (by rw [answer]; exact fun h => by cases h))
  have helloIs : helloOf (r.states n) = ch := by simp [helloOf, hello]
  have noRetry : (r.states n).retry = none := checked _ (by
    simp only [handshakeChecks, messageChecks, isRetry, ite_true]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_right _ List.mem_cons_self))))
  refine ⟨ch, run.hello.symm.trans hello,
    (run.retry_eq r.supported.retryRandom).symm.trans noRetry, ?_⟩
  rw [← helloIs]
  exact SentServerHello.helloRetryRequestOk r.supported pol suites groups
    (by rw [helloIs]; exact run.helloDecodes ch hello) isRetry checked sent encodable

#print axioms LabeledRun.helloRetryRequestOk

end TlsEngine
