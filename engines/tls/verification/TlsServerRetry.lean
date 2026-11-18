import TlsHelloRun
import TlsServerPolicy

/-! # The engine's HelloRetryRequest meets `Tls.HelloRetryRequestOk`

Spec done check 2, the first step of the server half of
`Tls.SentHandshakeEventOk` (`Tls.ServerReplyOk`, its `.retry` case): a
HelloRetryRequest the engine sends (its message checks and sender checks
hold, and it is encodable) meets the protocol's `Tls.HelloRetryRequestOk`
(RFC 8446 sections 4.1.3, 4.1.4, 4.2, 4.2.1, 4.2.2 and 4.2.8) for any
server policy whose suites and groups include the configuration's.

Then the whole `.retry` case of `Tls.ServerReplyOk` under the engine's
server policy (`answerPolicy`): the retry is the first, and no MUST-abort
of `Tls.ServerAbort` applies (`SentServerHello.retryReplyOk`,
`LabeledRun.retryReplyOk`). The `.hello` case is not yet covered.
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
    refine ⟨⟨gs, ExtIs.proto ext egs rfl (fun _ pv => pv.2.2), inGs⟩, groups _ (retryPart.1 g eg),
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

/-! ## No MUST-abort applies to a HelloRetryRequest -/

/-- RFC 8446 sections 4.1.1, 4.2.9, 4.2.11 and 4.2.11.2: before any retry,
a PSK with a valid binder (`BinderPsk`) is a PSK key exchange choice under
the engine's server policy, for a suite both sides support. -/
theorem BinderPsk.keyChoice {w : Codec} {k : Crypto} {cfg : Config} {c : State} {i : Nat}
    (supported : Supported w k cfg) (sel : Option Nat) (noRetry : c.retry = none)
    (bp : BinderPsk w k cfg c i) :
    ∃ s kc, s ∈ (helloOf c).cipherSuites ∧ s ∈ cfg.suites ∧
      Tls.KeyChoiceOk (answerPolicy w k cfg supported.records c sel) (helloOf c) s kc ∧
      kc.psk? = some i := by
  have ext := supported.codecExtensions
  obtain ⟨o, identity, p, suite, info, eo, hid, byId, _, hb, suiteCfg, suiteCh, hinfo, hashEq,
    mode⟩ := bp
  have known : knownPsk w cfg (helloOf c) i = some p := (knownPsk_of eo hid).trans byId
  have offered : Tls.OfferedPsksOf (helloOf c) o := ExtIs.proto ext eo rfl (fun _ pv => pv.2.2)
  have lt : i < o.identities.length := (List.getElem?_eq_some_iff.mp hid).1
  have hashIs : (answerPolicy w k cfg supported.records c sel).pskHash i = Tls.suiteHash suite := by
    simp only [answerPolicy, known, Option.map_some]
    rw [supported.records.suiteHash _ _ hinfo, hashEq]
  have hashSome : (answerPolicy w k cfg supported.records c sel).pskHash i ≠ none := by
    simp [answerPolicy, known]
  have valid : (answerPolicy w k cfg supported.records c sel).binderValid (helloOf c) i := by
    refine ⟨o, p.hash, offered, by simp [answerPolicy, known], ?_⟩
    rw [hb]
    have prior : (answerPolicy w k cfg supported.records c sel).prior = none := by
      simp only [answerPolicy, noRetry]
      split <;> simp_all
    have transcript : binderTranscript w k p.hash c (helloOf c) = w.truncateHello (helloOf c) := by
      simp only [binderTranscript, noRetry]
      split <;> simp_all
    have key : (answerPolicy w k cfg supported.records c sel).binderKey i = binderKeyOf w k p := by
      simp [answerPolicy, known]
    simp only [binder, transcript, truncateHello_of eo, prior, key]
    rfl
  rcases mode with ⟨ms, ems, m0⟩ | ⟨⟨ms, ems, m1⟩, g, gcfg, gs, egs, inGs⟩
  · exact ⟨suite, .psk i, suiteCh, suiteCfg,
      ⟨⟨o, offered, lt⟩, hashIs, hashSome, valid,
        ⟨ms, ExtIs.proto ext ems rfl (fun _ pv => pv.2.2), m0⟩⟩, rfl⟩
  · exact ⟨suite, .pskDhe i g, suiteCh, suiteCfg,
      ⟨⟨o, offered, lt⟩, hashIs, hashSome, valid,
        ⟨ms, ExtIs.proto ext ems rfl (fun _ pv => pv.2.2), m1⟩,
        ⟨gs, ExtIs.proto ext egs rfl (fun _ pv => pv.2.2), inGs⟩, gcfg⟩, rfl⟩

#print axioms BinderPsk.keyChoice

/-- Spec done check 2, sender side: RFC 8446 sections 4.1.1, 4.1.3, 4.1.4,
4.2, 4.2.1, 4.2.2, 4.2.3, 4.2.8 and 4.2.11, RFC 7301 section 3.2. A
HelloRetryRequest the engine sends answering the ClientHello it holds is a
reply `Tls.ServerReplyOk` allows under the engine's server policy
(`answerPolicy`, selecting no PSK): the state holds no earlier retry, the
HelloRetryRequest meets `Tls.HelloRetryRequestOk`, and no MUST-abort of
`Tls.ServerAbort` applies (a common suite, a key exchange choice, a common
application protocol, and for certificate authentication
"signature_algorithms" all exist). -/
theorem SentServerHello.retryReplyOk {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {hrr : ServerHello} (supported : Supported w k cfg)
    (decodes : ∀ e ∈ (helloOf c).exts, interpreted e.etype = true →
      (w.extension .ch e.etype e.data).isSome)
    (isRetry : hrr.random = w.retryRandom)
    (checked : Good (handshakeChecks w k cfg c .server (.serverHello hrr)))
    (sent : SenderChecks w k cfg c.nowMs c .server (.serverHello hrr))
    (encodable : w.encodable (.serverHello hrr)) :
    Tls.ServerReplyOk (answerPolicy w k cfg supported.records c none) c.retry (helloOf c)
      (.retry hrr) := by
  have ext := supported.codecExtensions
  have noRetry : c.retry = none := checked _ (by
    simp only [handshakeChecks, messageChecks, isRetry, ite_true]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_right _ List.mem_cons_self))))
  have ok := SentServerHello.helloRetryRequestOk supported
    (answerPolicy w k cfg supported.records c none) (fun _ h => h) (fun _ h => h) decodes isRetry
    checked sent.1 encodable
  have opened : RetryOpen w k cfg c := by
    obtain ⟨_, _, retryPart, _⟩ := sent.1
    simp only [isRetry, ↓reduceIte] at retryPart
    exact retryPart.2
  refine ⟨noRetry, ok, fun a abort => ?_⟩
  obtain ⟨_, _, _, _, suiteIn, suiteHash, suitePol, _⟩ := ok
  cases abort with
  | noSuite _ noSuite _ =>
    rcases noSuite _ suiteIn with h | h
    · exact h suitePol
    · exact suiteHash h
  | noKeyExchange _ noChoice _ =>
    rcases opened with ⟨⟨g, gcfg, gs, egs, inGs⟩, _⟩ | ⟨i, bp⟩
    · exact noChoice hrr.cipherSuite (.dhe g) suiteIn suitePol
        ⟨⟨gs, ExtIs.proto ext egs rfl (fun _ pv => pv.2.2), inGs⟩, gcfg⟩
    · obtain ⟨s, kc, sCh, sCfg, choice, _⟩ := bp.keyChoice supported none noRetry
      exact noChoice s kc sCh sCfg choice
  | noProtocol configured has disjoint =>
    obtain ⟨d, found⟩ := Option.isSome_iff_exists.mp ((has_iff _ _).mpr has)
    obtain ⟨v, ev, pv⟩ := decoded ext decodes rfl found
    cases v <;> simp +decide [ExtValue.Parses] at pv
    rename_i names
    obtain ⟨n, hn, inCfg⟩ := sent.2 configured names ev
    exact disjoint n ⟨names, ExtIs.proto ext ev rfl (fun _ pv => pv.2.2), hn⟩ inCfg
  | badBinder _ _ selected _ => simp [answerPolicy] at selected
  | noSigAlgsNoPsk noSigAlgs onlyCert =>
    rcases opened with ⟨_, sigAlgs⟩ | ⟨i, bp⟩
    · exact noSigAlgs ((has_iff _ _).mp sigAlgs)
    · obtain ⟨s, kc, sCh, sCfg, choice, isPsk⟩ := bp.keyChoice supported none noRetry
      have := onlyCert s kc sCh sCfg choice
      rw [isPsk] at this
      cases this

#print axioms SentServerHello.retryReplyOk

/-- Spec done check 2, the HelloRetryRequest case of `Tls.ServerReplyOk` at
run level (RFC 8446 sections 4.1.1, 4.1.3, 4.1.4, 4.2, 4.2.1, 4.2.2, 4.2.3,
4.2.8 and 4.2.11, RFC 7301 section 3.2): when step `n` of a run sends a
HelloRetryRequest (alone or as a flight of one), it answers the history's
last ClientHello with a reply `Tls.ServerReplyOk` allows, for the history's
retry and the engine's server policy at step `n` selecting no PSK. Nothing
about the state is assumed. -/
theorem LabeledRun.retryReplyOk {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) (pskLimits : PskLimits cfg) {n : Nat} {hrr : ServerHello}
    (input : r.inputs n = .send (.serverHello hrr) ∨ r.inputs n = .sendFlight [.serverHello hrr])
    (isRetry : hrr.random = w.retryRandom) :
    ∃ ch, (Tls.historyClientHellos (hist (r.trace n))).getLast? = some ch ∧
      Tls.ServerReplyOk (answerPolicy w k cfg r.supported.records (r.states n) none)
        (Tls.historyRetry (hist (r.trace n))) ch (.retry hrr) := by
  obtain ⟨running, ⟨_, order⟩, checked, sent, encodable⟩ := (r.step n).retryChecked input isRetry
  obtain ⟨server, answer, _⟩ := nextPhase_serverHello order
  rw [server] at checked sent
  have run := (r.agree pskLimits n).running running
  obtain ⟨ch, hello⟩ := Option.isSome_iff_exists.mp
    (run.helloPhase (by rw [answer]; exact fun h => by cases h))
  have helloIs : helloOf (r.states n) = ch := by simp [helloOf, hello]
  refine ⟨ch, run.hello.symm.trans hello, ?_⟩
  rw [← run.retry_eq r.supported.retryRandom, ← helloIs]
  exact SentServerHello.retryReplyOk r.supported (by rw [helloIs]; exact run.helloDecodes ch hello)
    isRetry checked sent encodable

#print axioms LabeledRun.retryReplyOk

end TlsEngine
