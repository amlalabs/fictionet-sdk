import TlsServerRetry

/-! # The engine's ServerHello answers meet `Tls.ServerReplyOk`

Spec done check 2, the server half of `Tls.SentHandshakeEventOk` for a
ServerHello that is not a HelloRetryRequest. The engine's server policy
(`answerPolicy`) selects the PSK index the ServerHello names.

- A ServerHello whose selected binder fails makes the engine abort with
  decrypt_error (`Step.invalidSelectedBinder`). That abort is one
  `Tls.ServerReplyOk` allows: `Tls.ServerAbort.badBinder`
  (`SentServerHello.badBinderReplyOk`).
-/

namespace TlsEngine

/-! ## Reading the hello's offer -/

/-- RFC 8446 section 4.2.11: an identity at index `i` of the ClientHello's
offer comes from its decoded pre_shared_key. -/
theorem selectedIdentity_some {w : Codec} {ch : ClientHello} {i : Nat} {identity : PskIdentity}
    (h : selectedIdentity w ch i = some identity) :
    ∃ o, ExtIs w ch.exts 41 (.offeredPsks o) ∧ o.identities[i]? = some identity := by
  unfold selectedIdentity at h
  cases found : findExt ch.exts 41 with
  | none => simp [found] at h
  | some d =>
    rw [found, Option.bind_some] at h
    cases dec : w.extension .ch 41 d with
    | none => simp [dec] at h
    | some v =>
      rw [dec] at h
      cases v <;> simp at h
      exact ⟨_, ⟨d, found, dec⟩, h⟩

/-- RFC 8446 section 4.2.11: a ClientHello carries one offer. -/
theorem offeredPsksOf_unique {ch : ClientHello} {o o' : Tls.OfferedPsks}
    (h : Tls.OfferedPsksOf ch o) (h' : Tls.OfferedPsksOf ch o') : o = o' := by
  obtain ⟨d, f, p⟩ := h
  obtain ⟨d', f', p'⟩ := h'
  rw [f] at f'
  cases f'
  exact Tls.offeredPsksG_prefixFree.unique p p'

/-- The fact a check list states, from its being good. -/
theorem Good.fact {cs : Checks} (good : Good cs) {P : Prop} {a : UInt8} (mem : (P, a) ∈ cs) : P :=
  good (P, a) mem

/-! ## A selected binder that fails -/

/-- Spec done check 2, sender side: RFC 8446 sections 4.2.11, 4.2.11.2 and
6.2. When the engine's ServerHello selects a PSK whose binder fails
(`Step.invalidSelectedBinder`), its decrypt_error abort is a reply
`Tls.ServerReplyOk` allows under the engine's server policy selecting that
PSK: the selected binder does not validate (`Tls.ServerAbort.badBinder`).
The sender's checks keep an expired ticket from being selected
(`SentServerHello`), so the failure is the binder's. -/
theorem SentServerHello.badBinderReplyOk {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {sh : ServerHello} (supported : Supported w k cfg) {i : Nat}
    (selected : selectedIndex w sh = some i)
    (checked : Good (ServerChecks w k cfg c sh))
    (sent : SentServerHello w k cfg c sh) (notRetry : sh.random ≠ w.retryRandom)
    (bad : ¬ SelectedBinder w k cfg c.nowMs c (helloOf c) sh) :
    Tls.ServerReplyOk (answerPolicy w k cfg supported.records c (selectedIndex w sh)) c.retry
      (helloOf c) (.abort 51) := by
  have ext := supported.codecExtensions
  have known := checked.fact (a := 47) (P := ∀ i, selectedIndex w sh = some i →
      ∃ p identity, selectedIdentity w (helloOf c) i = some identity ∧
        pskByIdentity cfg identity.identity = some p ∧
        (k.suite sh.cipherSuite).map SuiteInfo.hash = some p.hash) (by simp [ServerChecks])
  obtain ⟨p, identity, hsel, byId, _⟩ := known i selected
  obtain ⟨o, eo, hid⟩ := selectedIdentity_some hsel
  have fresh : p.external = true ∨ (p.issuedAt ≤ c.nowMs ∧ c.nowMs - p.issuedAt ≤ p.lifetime * 1000) := by
    obtain ⟨_, _, part, _⟩ := sent
    simp only [notRetry, ↓reduceIte] at part
    exact part.2.2.1 p (by simp [selectedPsk, selected, hsel, byId])
  have knownAt : knownPsk w cfg (helloOf c) i = some p := (knownPsk_of eo hid).trans byId
  refine ⟨by unfold Tls.Alert.IsError Tls.Alert.IsClosure; decide, .must, .badBinder i 51 (by simp [answerPolicy, selected, knownAt]) ?_⟩
  rintro ⟨o', h, offered', hashIs, hb'⟩
  have same : o' = o := offeredPsksOf_unique offered' (ExtIs.proto ext eo rfl (fun _ pv => pv.2.2))
  subst same
  have hh : h = p.hash := by
    simp only [answerPolicy, knownAt, Option.map_some, Option.some.injEq] at hashIs
    exact hashIs.symm
  subst hh
  have key : (answerPolicy w k cfg supported.records c (selectedIndex w sh)).binderKey i =
      binderKeyOf w k p := by simp [answerPolicy, knownAt]
  rw [key, ← answerPolicy_binder p eo] at hb'
  apply bad
  intro j hj
  rw [selected] at hj
  cases hj
  exact ⟨o', identity, p, eo, hid, byId, fresh, hb'⟩

#print axioms SentServerHello.badBinderReplyOk

/-- What a step asked to send a ServerHello that is not a HelloRetryRequest
does when the ServerHello's selected binder fails: it aborts with
decrypt_error (`Step.invalidSelectedBinder`, or `invalidSelectedBinderFlight`
for a flight of one), after the checks that the
ServerHello is otherwise one the server may send. A normal send is ruled
out, since its message checks include the selected binder. -/
theorem Step.badBinder {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {i : Input}
    {effects : List Effect} {sh : ServerHello} (step : Step w k cfg c i d effects)
    (sends : i = .send (.serverHello sh) ∨ i = .sendFlight [.serverHello sh])
    (notRetry : sh.random ≠ w.retryRandom)
    (bad : ¬ SelectedBinder w k cfg c.nowMs c (helloOf c) sh) :
    c.failed = false ∧ c.phase = .answerHello ∧ (selectedIndex w sh).isSome ∧
    Good (commonHelloChecks w k c sh ++ ServerChecks w k cfg c sh) ∧
    SenderChecks w k cfg c.nowMs c .server (.serverHello sh) ∧ Abort w k cfg c 51 d effects := by
  rcases sends with sends | sends <;> rw [sends] at step
  · cases step with
    | send _ _ _ _ _ _ _ order checked _ _ _ =>
      exfalso
      apply bad
      obtain ⟨server, _, _⟩ := nextPhase_serverHello order
      exact checked.fact (a := 51) (by
        simp only [handshakeChecks, messageChecks, server, notRetry, ne_eq, not_false_eq_true,
          and_self, ↓reduceIte]
        simp)
    | invalidSelectedBinder _ _ _ running _ _ phase _ isSome checked sent _ abort =>
      exact ⟨running, phase, isSome, checked, sent, abort⟩
  · cases step with
    | sendFlight _ _ _ _ _ _ _ _ flight _ =>
      exfalso
      cases flight with
      | last _ _ _ order checked _ _ =>
        apply bad
        obtain ⟨server, _, _⟩ := nextPhase_serverHello order
        exact checked.fact (a := 51) (by
          simp only [handshakeChecks, messageChecks, server, notRetry, ne_eq, not_false_eq_true,
            and_self, ↓reduceIte]
          simp)
      | more _ _ _ _ _ _ _ _ _ _ _ rest => cases rest
    | invalidSelectedBinderFlight _ _ _ running _ _ phase _ isSome checked sent _ abort =>
      exact ⟨running, phase, isSome, checked, sent, abort⟩

/-- Spec done check 2, the bad-binder abort at run level (RFC 8446 sections
4.2.11, 4.2.11.2 and 6.2): when step `n` of a run is asked to send a
ServerHello that is not a HelloRetryRequest and its selected binder fails,
the step aborts with decrypt_error, and that abort answers the history's
last ClientHello with a reply `Tls.ServerReplyOk` allows, for the history's
retry and the engine's server policy at step `n` selecting the
ServerHello's PSK. Nothing about the state is assumed. -/
theorem LabeledRun.badBinderReplyOk {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) (pskLimits : PskLimits cfg) {n : Nat} {sh : ServerHello}
    (input : r.inputs n = .send (.serverHello sh) ∨ r.inputs n = .sendFlight [.serverHello sh])
    (notRetry : sh.random ≠ w.retryRandom)
    (bad : ¬ SelectedBinder w k cfg (r.states n).nowMs (r.states n) (helloOf (r.states n)) sh) :
    Abort w k cfg (r.states n) 51 (r.states (n + 1)) (r.effects n) ∧
    ∃ ch, (Tls.historyClientHellos (hist (r.trace n))).getLast? = some ch ∧
      Tls.ServerReplyOk (answerPolicy w k cfg r.supported.records (r.states n) (selectedIndex w sh))
        (Tls.historyRetry (hist (r.trace n))) ch (.abort 51) := by
  obtain ⟨running, phase, isSome, checked, sent, abort⟩ := (r.step n).badBinder input notRetry bad
  refine ⟨abort, ?_⟩
  have run := (r.agree pskLimits n).running running
  obtain ⟨ch, hello⟩ := Option.isSome_iff_exists.mp
    (run.helloPhase (by rw [phase]; exact fun h => by cases h))
  have helloIs : helloOf (r.states n) = ch := by simp [helloOf, hello]
  obtain ⟨i, selected⟩ := Option.isSome_iff_exists.mp isSome
  refine ⟨ch, run.hello.symm.trans hello, ?_⟩
  rw [← run.retry_eq r.supported.retryRandom, ← helloIs]
  exact SentServerHello.badBinderReplyOk r.supported selected
    (fun x hx => checked x (List.mem_append_right _ hx)) sent.1 notRetry bad

#print axioms LabeledRun.badBinderReplyOk


/-! ## Reading the ServerHello's choice -/

theorem selectedIndex_ext {w : Codec} {sh : ServerHello} {i : Nat}
    (h : selectedIndex w sh = some i) :
    ∃ j : UInt16, ExtIs w sh.exts 41 (.selectedPsk j) ∧ j.toNat = i := by
  unfold selectedIndex at h
  cases found : findExt sh.exts 41 with
  | none => simp [found] at h
  | some d =>
    rw [found, Option.bind_some] at h
    cases dec : w.extension .sh 41 d with
    | none => simp [dec] at h
    | some v =>
      rw [dec] at h
      cases v <;> simp at h
      exact ⟨_, ⟨d, found, dec⟩, h⟩

theorem selectedShare_ext {w : Codec} {sh : ServerHello} {e : KeyShareEntry}
    (h : selectedShare w sh = some e) : ExtIs w sh.exts 51 (.share e) := by
  unfold selectedShare at h
  cases found : findExt sh.exts 51 with
  | none => simp [found] at h
  | some d =>
    rw [found, Option.bind_some] at h
    cases dec : w.extension .sh 51 d with
    | none => simp [dec] at h
    | some v =>
      rw [dec] at h
      cases v <;> simp at h
      subst h
      exact ⟨d, found, dec⟩

section decodes
variable {w : Codec} (ext : CodecExtensions w) {sh : ServerHello}
  (dec : ∀ e ∈ sh.exts, interpreted e.etype = true → (w.extension .sh e.etype e.data).isSome)
include ext dec

/-- A ServerHello whose extensions decode names no PSK only without
pre_shared_key. -/
theorem selectedIndex_none (h : selectedIndex w sh = none) : ¬ Tls.HasExt sh.exts 41 := by
  intro has
  obtain ⟨d, found⟩ := Option.isSome_iff_exists.mp ((has_iff _ _).mpr has)
  obtain ⟨v, ⟨d', found', dv⟩, pv⟩ := decoded ext dec rfl found
  cases v <;> simp [ExtValue.Parses] at pv
  have dv' : w.extension .sh 41 d' = some (.selectedPsk _) := dv
  simp [selectedIndex, found', dv'] at h

/-- A ServerHello whose extensions decode names no share only without
key_share. -/
theorem selectedShare_none (h : selectedShare w sh = none) : ¬ Tls.HasExt sh.exts 51 := by
  intro has
  obtain ⟨d, found⟩ := Option.isSome_iff_exists.mp ((has_iff _ _).mpr has)
  obtain ⟨v, ⟨d', found', dv⟩, pv⟩ := decoded ext dec rfl found
  cases v <;> simp [ExtValue.Parses] at pv
  have dv' : w.extension .sh 51 d' = some (.share _) := dv
  simp [selectedShare, found', dv'] at h

end decodes

/-- RFC 8446 sections 4.1.1, 4.2.8, 4.2.9 and 4.2.11: the key exchange a
ServerHello makes, read off its pre_shared_key and key_share. A
ServerHello carries at least one of them (`ServerChecks`). -/
def keyChoiceOf (w : Codec) (sh : ServerHello) : Tls.KeyChoice :=
  match selectedIndex w sh, selectedShare w sh with
  | some i, some e => .pskDhe i e.group
  | some i, none => .psk i
  | none, some e => .dhe e.group
  | none, none => .psk 0

theorem keyChoiceOf_psk {w : Codec} {sh : ServerHello}
    (some_ : (selectedIndex w sh).isSome ∨ (selectedShare w sh).isSome) :
    (keyChoiceOf w sh).psk? = selectedIndex w sh := by
  unfold keyChoiceOf
  split <;> simp_all [Tls.KeyChoice.psk?]

theorem keyChoiceOf_group {w : Codec} {sh : ServerHello}
    (some_ : (selectedIndex w sh).isSome ∨ (selectedShare w sh).isSome) :
    (keyChoiceOf w sh).group? = (selectedShare w sh).map Tls.KeyShareEntry.group := by
  unfold keyChoiceOf
  split <;> simp_all [Tls.KeyChoice.group?]

/-! ## The policy's facts in any state -/

/-- RFC 8446 section 4.2.11.2: when the ServerHello's selected binder
validates (`SelectedBinder`), the binder is valid under the engine's server
policy, for the offered identity the engine read. -/
theorem SelectedBinder.binderValid {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {sh : ServerHello} (supported : Supported w k cfg) (sel : Option Nat) {now i : Nat}
    (selected : selectedIndex w sh = some i)
    (sb : SelectedBinder w k cfg now c (helloOf c) sh) :
    ∃ o identity p, ExtIs w (helloOf c).exts 41 (.offeredPsks o) ∧
      o.identities[i]? = some identity ∧ pskByIdentity cfg identity.identity = some p ∧
      (answerPolicy w k cfg supported.records c sel).binderValid (helloOf c) i := by
  obtain ⟨o, identity, p, eo, hid, byId, _, hb⟩ := sb i selected
  have knownAt : knownPsk w cfg (helloOf c) i = some p := (knownPsk_of eo hid).trans byId
  refine ⟨o, identity, p, eo, hid, byId, o, p.hash,
    ExtIs.proto supported.codecExtensions eo rfl (fun _ pv => pv.2.2),
    by simp [answerPolicy, knownAt], ?_⟩
  have key : (answerPolicy w k cfg supported.records c sel).binderKey i = binderKeyOf w k p := by
    simp [answerPolicy, knownAt]
  rw [hb, key]
  exact congrArg some (answerPolicy_binder p eo)

/-- RFC 8446 sections 4.2.10 and 4.2.11.1: the engine's server policy
records its age check of the selected resumption PSK, in any state:
`Tls.ServerTicketAgeOk`. -/
theorem answerPolicy_ticketAgeOk {w : Codec} {k : Crypto} {cfg : Config}
    {services : RecordServicesOk w k} {c : State} {sel : Option Nat} (ext : CodecExtensions w) :
    Tls.ServerTicketAgeOk (answerPolicy w k cfg services c sel) (helloOf c) := by
  intro _ i t elapsed hsel htk
  have hsel' : (sel.filter fun i => (knownPsk w cfg (helloOf c) i).isSome) = some i := hsel
  obtain ⟨isSel, knownSome⟩ := Option.filter_eq_some_iff.mp hsel'
  obtain ⟨p, knownAt⟩ := Option.isSome_iff_exists.mp knownSome
  obtain ⟨identity, hid, byId⟩ := Option.bind_eq_some_iff.mp knownAt
  obtain ⟨o, eo, hido⟩ := selectedIdentity_some hid
  have sameId : p.identity = identity.identity := by
    simpa using List.find?_some byId
  have htk' : (match (knownPsk w cfg (helloOf c) i).map (originAt c.nowMs) with
      | some (.ticket t age _ _ _) => some (t, age)
      | _ => none) = some (t, elapsed) := htk
  rw [knownAt] at htk'
  cases ext_ : p.external with
  | true => simp [originAt, ext_] at htk'
  | false =>
    simp only [Option.map_some, originAt, ext_, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq, Prod.mk.injEq] at htk'
    obtain ⟨rfl, rfl⟩ := htk'
    refine ⟨o, identity, ExtIs.proto ext eo rfl (fun _ pv => pv.2.2), hido, ?_, ?_⟩
    · simp [sameId]
    · simp [answerPolicy, hsel', ageCheck, hid, byId, ext_]


/-! ## The ServerHello -/

/-- RFC 8446 section 4.3.1 and RFC 9001 section 8.2: the smallest
EncryptedExtensions a server may send. Over a byte stream it is empty; over
QUIC it carries only quic_transport_parameters, whose contents QUIC
supplies (empty here; TLS states no grammar for them). -/
def minimalEncryptedExtensions (cfg : Config) : List Extension :=
  if cfg.transport = .quic then [⟨57, []⟩] else []

/-- RFC 8446 section 4.3.1, RFC 6066 section 3, RFC 7301 section 3, RFC
9001 section 8.2: the minimal EncryptedExtensions, selecting no application
protocol and declining early data, meets `Tls.EncryptedExtensionsOk` for
any ServerHello choice under the engine's server policy (it does not use the
server name), when over QUIC the held ClientHello carries
quic_transport_parameters (which the engine's receive checks require). -/
theorem minimalEncryptedExtensionsOk {w : Codec} {k : Crypto} {cfg : Config}
    {services : RecordServicesOk w k} {c : State} {sel : Option Nat} (suite : UInt16)
    (kc : Tls.KeyChoice) (quicHello : cfg.transport = .quic → Has (helloOf c).exts 57) :
    Tls.EncryptedExtensionsOk (answerPolicy w k cfg services c sel) (helloOf c) suite kc none false
      (minimalEncryptedExtensions cfg) := by
  have transport : (answerPolicy w k cfg services c sel).transport = cfg.transport := rfl
  unfold minimalEncryptedExtensions
  by_cases quic : cfg.transport = .quic
  · simp only [quic, ↓reduceIte]
    refine ⟨?_, by simp [Tls.NoDupExts], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp +decide [Tls.encryptedExtensionsG, Tls.extsG, Tls.listVec, Tls.Bound.Holds, Tls.vec,
        Tls.extensionG]
    · intro ext _ h hx
      obtain ⟨_, found, _⟩ := hx
      rcases h with rfl | rfl <;> simp +decide [Tls.findExt, Tls.ExtType.clientCertificateType,
        Tls.ExtType.serverCertificateType] at found
    · intro h
      simp [answerPolicy] at h
    · intro e he
      rw [List.mem_singleton] at he
      subst he
      obtain ⟨x, hx, xt⟩ := (has_iff _ _).mp (quicHello quic)
      exact ⟨List.mem_map.mpr ⟨x, hx, xt⟩, Or.inl ⟨transport.trans quic, rfl, Or.inr rfl⟩⟩
    · rw [transport]
      exact ⟨fun _ => ⟨⟨57, []⟩, List.mem_singleton_self _, rfl⟩, fun _ => quic⟩
    · rintro ⟨_, h, e⟩
      rw [List.mem_singleton] at h
      subst h
      simp [Tls.ExtType.alpn] at e
    · constructor
      · intro h
        cases h
      · rintro ⟨_, h, e⟩
        rw [List.mem_singleton] at h
        subst h
        simp [Tls.ExtType.earlyData] at e
    · intro h
      cases h
  · simp only [quic, ↓reduceIte]
    refine ⟨?_, List.nodup_nil, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Tls.encryptedExtensionsG, Tls.extsG, Tls.listVec, Tls.Bound.Holds, Tls.vec]
    · intro _ _ _ h
      obtain ⟨_, h, _⟩ := h
      simp [Tls.findExt] at h
    · intro h
      simp [answerPolicy] at h
    · intro _ h
      cases h
    · rw [transport]
      exact ⟨fun h => absurd h quic, fun ⟨_, h, _⟩ => by cases h⟩
    · rintro ⟨_, h, _⟩
      cases h
    · constructor
      · intro h
        cases h
      · rintro ⟨_, h, _⟩
        cases h
    · intro h
      cases h

/-- Over a byte stream the minimal EncryptedExtensions is empty, and an
empty EncryptedExtensions meets `Tls.EncryptedExtensionsOk` (RFC 9001
section 8.2 makes an empty one wrong over QUIC). -/
theorem emptyEncryptedExtensionsOk {w : Codec} {k : Crypto} {cfg : Config}
    {services : RecordServicesOk w k} {c : State} {sel : Option Nat} (suite : UInt16)
    (kc : Tls.KeyChoice) (stream : cfg.transport = .stream) :
    Tls.EncryptedExtensionsOk (answerPolicy w k cfg services c sel) (helloOf c) suite kc none false
      [] := by
  have := minimalEncryptedExtensionsOk (w := w) (k := k) (cfg := cfg) (c := c)
    (services := services) (sel := sel) suite kc
    (fun h => absurd (stream.symm.trans h) (by decide))
  simpa [minimalEncryptedExtensions, stream] using this

/-- Spec done check 2, sender side: RFC 8446 sections 4.1.1, 4.1.3, 4.1.4,
4.2, 4.2.1, 4.2.3, 4.2.8, 4.2.8.1, 4.2.8.2, 4.2.9, 4.2.10, 4.2.11 and
4.2.11.2, RFC 7301 section 3.2. A ServerHello the engine sends answering
the ClientHello it holds (not a HelloRetryRequest; its message checks and
sender checks hold, and it is encodable), together with any
EncryptedExtensions that meets `Tls.EncryptedExtensionsOk` for the
ServerHello's suite and key exchange (`keyChoiceOf`), is a reply
`Tls.ServerReplyOk` allows under the engine's server policy selecting the
ServerHello's PSK. The hypotheses are what a running engine keeps: the held
ClientHello and the saved HelloRetryRequest decode, and the local key
shares were generated. -/
theorem SentServerHello.helloReplyWith {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {sh : ServerHello} (supported : Supported w k cfg) (server : cfg.side = .server)
    (decodes : ∀ e ∈ (helloOf c).exts, interpreted e.etype = true →
      (w.extension .ch e.etype e.data).isSome)
    (retryDecodes : ∀ hrr, c.retry = some hrr → ∀ e ∈ hrr.exts, interpreted e.etype = true →
      (w.extension .hrr e.etype e.data).isSome)
    (generated : Generated k c)
    (notRetry : sh.random ≠ w.retryRandom)
    (checked : Good (handshakeChecks w k cfg c .server (.serverHello sh)))
    (sent : SenderChecks w k cfg c.nowMs c .server (.serverHello sh))
    (encodable : w.encodable (.serverHello sh)) (alpn : Option Bytes) (early : Bool)
    (ee : List Extension)
    (eeOk : Tls.EncryptedExtensionsOk (answerPolicy w k cfg supported.records c (selectedIndex w sh))
      (helloOf c) sh.cipherSuite (keyChoiceOf w sh) alpn early ee) :
    Tls.ServerReplyOk (answerPolicy w k cfg supported.records c (selectedIndex w sh)) c.retry
      (helloOf c) (.hello sh ee) := by
  have ext := supported.codecExtensions
  have groupServices : GroupServicesOk k cfg.groups := supported.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [handshakeChecks, messageChecks, notRetry, server, ↓reduceIte, ne_eq,
    not_false_eq_true, and_self] at checked
  have common : Good (commonHelloChecks w k c sh) := fun x hx => checked x (by simp [hx])
  have sc : Good (ServerChecks w k cfg c sh) := fun x hx => checked x (by simp [hx])
  have sb : SelectedBinder w k cfg c.nowMs c (helloOf c) sh := checked.fact (a := 51) (by simp)
  have echo := common.fact (P := sh.legacySessionIdEcho = (helloOf c).legacySessionId) (a := 47)
    (by simp [commonHelloChecks])
  have suiteIn := common.fact (P := sh.cipherSuite ∈ (helloOf c).cipherSuites) (a := 47)
    (by simp [commonHelloChecks])
  have comp := common.fact (P := sh.legacyCompressionMethod = 0) (a := 47)
    (by simp [commonHelloChecks])
  have has43 := common.fact (P := Has sh.exts 43) (a := 70) (by simp [commonHelloChecks])
  have ver := common.fact (P := ExtIs w sh.exts 43 (.version 0x0304)) (a := 47)
    (by simp [commonHelloChecks])
  have suiteSome := common.fact (P := (k.suite sh.cipherSuite).isSome) (a := 47)
    (by simp [commonHelloChecks])
  have nodup := sc.fact (P := (extTypes sh.exts).Nodup) (a := 47) (by simp [ServerChecks, extChecks])
  have decSh := sc.fact (P := ∀ e ∈ sh.exts, interpreted e.etype = true →
    (w.extension .sh e.etype e.data).isSome) (a := 50) (by simp [ServerChecks, extChecks])
  have resp := sc.fact (P := Responses (helloOf c).exts sh.exts false) (a := 110)
    (by simp [ServerChecks, extChecks])
  have either := sc.fact (P := Has sh.exts 41 ∨ Has sh.exts 51) (a := 109) (by simp [ServerChecks])
  have certSigs := sc.fact (P := ¬ Has sh.exts 41 → Has (helloOf c).exts 13) (a := 109)
    (by simp [ServerChecks])
  have retried := sc.fact (P := ∀ old, c.retry = some old → sh.cipherSuite = old.cipherSuite ∧
    ∀ g, ExtIs w old.exts 51 (.selectedGroup g) →
      ∃ entry, selectedShare w sh = some entry ∧ entry.group = g) (a := 47) (by simp [ServerChecks])
  have shareOk := sc.fact (P := ∀ entry, selectedShare w sh = some entry →
    offered w (helloOf c) entry.group ∧ grouped w (helloOf c) entry.group ∧
    k.validPublic entry.group entry.keyExchange = true) (a := 47) (by simp [ServerChecks])
  have pskOk := sc.fact (P := ∀ i, selectedIndex w sh = some i →
    ∃ p identity, selectedIdentity w (helloOf c) i = some identity ∧
      pskByIdentity cfg identity.identity = some p ∧
      (k.suite sh.cipherSuite).map SuiteInfo.hash = some p.hash) (a := 47) (by simp [ServerChecks])
  have modeOk := sc.fact (P := Has sh.exts 41 →
    (open Classical in if Has sh.exts 51 then modes w (helloOf c) 1 else modes w (helloOf c) 0))
    (a := 47)
    (by simp [ServerChecks])
  obtain ⟨version, suiteCfg, part, extsPart⟩ := sent.1
  simp only [notRetry, ↓reduceIte] at part extsPart
  obtain ⟨_, ownShare, _⟩ := part
  obtain ⟨info, hinfo⟩ := Option.isSome_iff_exists.mp suiteSome
  have suiteHash : Tls.suiteHash sh.cipherSuite = some info.hash :=
    supported.records.suiteHash _ _ hinfo
  -- the ServerHello names a PSK or a share
  have some_ : (selectedIndex w sh).isSome ∨ (selectedShare w sh).isSome := by
    rcases either with h | h
    · refine Or.inl ?_
      cases hi : selectedIndex w sh with
      | some _ => rfl
      | none => exact absurd ((has_iff _ _).mp h) (selectedIndex_none ext decSh hi)
    · refine Or.inr ?_
      cases hs : selectedShare w sh with
      | some _ => rfl
      | none => exact absurd ((has_iff _ _).mp h) (selectedShare_none ext decSh hs)
  have pskIs := keyChoiceOf_psk some_
  have groupIs := keyChoiceOf_group some_
  set pol := answerPolicy w k cfg supported.records c (selectedIndex w sh) with hpol
  -- the selected PSK: offered, known, compatible, with a valid binder
  have pskFacts : ∀ i, selectedIndex w sh = some i →
      (∃ o, Tls.OfferedPsksOf (helloOf c) o ∧ i < o.identities.length) ∧
      pol.pskHash i = Tls.suiteHash sh.cipherSuite ∧ pol.pskHash i ≠ none ∧
      pol.binderValid (helloOf c) i ∧ pol.selectedPsk = some i := by
    intro i hi
    obtain ⟨p, identity, hsel, byId, hashEq⟩ := pskOk i hi
    obtain ⟨o, eo, hid⟩ := selectedIdentity_some hsel
    have knownAt : knownPsk w cfg (helloOf c) i = some p := (knownPsk_of eo hid).trans byId
    obtain ⟨_, _, _, _, _, _, valid⟩ := SelectedBinder.binderValid supported (selectedIndex w sh) hi sb
    rw [hinfo] at hashEq
    simp only [Option.map_some, Option.some.injEq] at hashEq
    refine ⟨⟨o, ExtIs.proto ext eo rfl (fun _ pv => pv.2.2),
      (List.getElem?_eq_some_iff.mp hid).1⟩, ?_, ?_, valid, ?_⟩
    · simp [hpol, answerPolicy, knownAt, suiteHash, hashEq]
    · simp [hpol, answerPolicy, knownAt]
    · simp [hpol, answerPolicy, hi, knownAt]
  -- the selected share: a group both sides support, which the client sent a share for
  have groupFacts : ∀ e, selectedShare w sh = some e →
      Tls.InClientGroups (helloOf c) e.group ∧ e.group ∈ pol.groups ∧
      Tls.InClientShares (helloOf c) e.group := by
    intro e hs
    obtain ⟨⟨ks, eks, entry, inKs, isG⟩, ⟨gs, egs, inGs⟩, _⟩ := shareOk e hs
    exact ⟨⟨gs, ExtIs.proto ext egs rfl (fun _ pv => pv.2.2), inGs⟩, (ownShare e hs).1,
      ⟨ks, ExtIs.proto ext eks rfl (fun _ pv => pv.2.2), entry, inKs, isG⟩⟩
  have hasPsk : ∀ i, selectedIndex w sh = some i → Has sh.exts 41 := by
    intro i hi
    obtain ⟨_, ⟨d, found, _⟩, _⟩ := selectedIndex_ext hi
    simp [Has, found]
  have hasShare : ∀ e, selectedShare w sh = some e → Has sh.exts 51 := by
    intro e hs
    obtain ⟨d, found, _⟩ := selectedShare_ext hs
    simp [Has, found]
  have noShare : selectedShare w sh = none → ¬ Has sh.exts 51 := fun hs h =>
    selectedShare_none ext decSh hs ((has_iff _ _).mp h)
  have choice : Tls.KeyChoiceOk pol (helloOf c) sh.cipherSuite (keyChoiceOf w sh) := by
    unfold keyChoiceOf
    split
    · rename_i i e hi hs
      obtain ⟨offeredAt, hashIs, hashSome, valid, _⟩ := pskFacts i hi
      have mode := modeOk (hasPsk i hi)
      simp only [hasShare e hs, ↓reduceIte] at mode
      obtain ⟨ms, ems, m1⟩ := mode
      obtain ⟨inGroups, inPol, _⟩ := groupFacts e hs
      exact ⟨offeredAt, hashIs, hashSome, valid,
        ⟨ms, ExtIs.proto ext ems rfl (fun _ pv => pv.2.2), m1⟩, inGroups, inPol, supported.greaseFree.1 _ inPol⟩
    · rename_i i hi hs
      obtain ⟨offeredAt, hashIs, hashSome, valid, _⟩ := pskFacts i hi
      have mode := modeOk (hasPsk i hi)
      simp only [noShare hs, ↓reduceIte] at mode
      obtain ⟨ms, ems, m0⟩ := mode
      exact ⟨offeredAt, hashIs, hashSome, valid,
        ⟨ms, ExtIs.proto ext ems rfl (fun _ pv => pv.2.2), m0⟩⟩
    · rename_i e hi hs
      obtain ⟨inGroups, inPol, _⟩ := groupFacts e hs
      exact ⟨inGroups, inPol, supported.greaseFree.1 _ inPol⟩
    · rename_i hi hs
      simp [hi, hs] at some_
  -- the ServerHello itself
  have helloOk : Tls.ServerHelloOk (helloOf c) c.retry sh.cipherSuite (keyChoiceOf w sh) sh := by
    refine ⟨by simpa [Tls.Body.syn] using encodable.1, by rw [version]; rfl,
      fun h => notRetry (h.trans supported.retryRandom.symm), echo, rfl, suiteIn,
      by rw [suiteHash]; simp, comp, ?_, nodup, fun e he => ?_,
      ExtIs.proto ext ver rfl (fun _ pv => pv.2.2), ?_, ?_, ?_⟩
    · cases hx : sh.extensions with
      | none => simp [Has, findExt, Tls.ServerHello.exts, hx] at has43
      | some _ => rfl
    · have each := extsPart e he
      refine ⟨by simpa [Tls.ExtType.supportedVersions, Tls.ExtType.keyShare,
        Tls.ExtType.preSharedKey] using each.1, ?_, each.2⟩
      rcases resp e he with h | ⟨h, _⟩
      · exact h
      · cases h
    · rw [groupIs]
      cases hs : selectedShare w sh with
      | none => exact fun h => noShare hs ((has_iff _ _).mpr h)
      | some e =>
        obtain ⟨inGroups, _, inShares⟩ := groupFacts e hs
        obtain ⟨gCfg, ⟨secret, mem, pub⟩, valid⟩ := ownShare e hs
        obtain ⟨seed, hseed⟩ := generated _ mem
        obtain ⟨validPeer, validOwn, _⟩ := groupServices _ gCfg
        refine ⟨e, ExtIs.proto ext (selectedShare_ext hs) rfl (fun _ pv => pv.2.2), rfl, inShares,
          inGroups, fun ks eks entry inKs isG => ?_, ?_⟩
        · have v := valid ks (shares_of_proto ext decodes eks) entry inKs isG
          rw [isG] at v
          exact validPeer _ v
        · rw [← pub, show secret = k.privateKey e.group seed from hseed]
          exact validOwn seed
    · rw [pskIs]
      cases hi : selectedIndex w sh with
      | none => exact selectedIndex_none ext decSh hi
      | some i =>
        obtain ⟨j, ej, rfl⟩ := selectedIndex_ext hi
        exact ⟨by simpa [Tls.ExtType.preSharedKey] using
          ExtIs.proto ext ej rfl (fun _ pv => pv.2.2), j.toNat_lt⟩
    · intro hrr hr
      obtain ⟨sameSuite, groupFor⟩ := retried hrr hr
      refine ⟨sameSuite, fun g selected hg hsel => ?_⟩
      have eg : ExtIs w hrr.exts 51 (.selectedGroup g) :=
        extIs_of_proto ext (retryDecodes hrr hr) rfl Tls.keyShareHRR_prefixFree
          ExtValue.selectedGroup
          (fun d v pv => by
            cases v <;> simp [ExtValue.Parses] at pv ⊢
            exact pv) hg
      obtain ⟨entry, hs, isG⟩ := groupFor g eg
      rw [groupIs, hs] at hsel
      simp only [Option.map_some, Option.some.injEq] at hsel
      rw [← hsel, isG]
  refine ⟨answerPolicy_ticketAgeOk ext, sh.cipherSuite, keyChoiceOf w sh, alpn, early, suiteCfg,
    choice, ?_, ?_, ?_, helloOk, eeOk, ?_⟩
  · -- the client sent a share for the chosen group
    rintro ⟨g, hg, notShared⟩
    rw [groupIs] at hg
    obtain ⟨e, hs, rfl⟩ := Option.map_eq_some_iff.mp hg
    exact notShared (groupFacts e hs).2.2
  · -- the PSK accepted is the one selected
    rw [pskIs]
    cases hi : selectedIndex w sh with
    | none => simp [hpol, answerPolicy, hi]
    | some i => exact ((pskFacts i hi).2.2.2.2).symm
  · -- certificate authentication has signature_algorithms
    intro none_
    rw [pskIs] at none_
    exact (has_iff _ _).mp (certSigs (fun h => selectedIndex_none ext decSh none_
      ((has_iff _ _).mp h)))
  · -- a common application protocol, and the selected binder validates
    intro abort
    generalize ha : Tls.Alert.noApplicationProtocol = a at abort
    cases abort with
    | noSuite _ _ alert => rw [← ha] at alert; revert alert; decide
    | noKeyExchange _ _ alert => rw [← ha] at alert; revert alert; decide
    | noProtocol configured has disjoint =>
      obtain ⟨d, found⟩ := Option.isSome_iff_exists.mp ((has_iff _ _).mpr has)
      obtain ⟨v, ev, pv⟩ := decoded ext decodes rfl found
      cases v <;> simp +decide [ExtValue.Parses] at pv
      rename_i names
      obtain ⟨n, hn, inCfg⟩ := sent.2 configured names ev
      exact disjoint n ⟨names, ExtIs.proto ext ev rfl (fun _ pv => pv.2.2), hn⟩ inCfg
    | badBinder i _ selected notValid =>
      have selIdx : selectedIndex w sh = some i := by
        simp only [hpol, answerPolicy] at selected
        exact (Option.filter_eq_some_iff.mp selected).1
      exact notValid (pskFacts i selIdx).2.2.2.1
    | noSigAlgsNoPsk _ _ => revert ha; decide

#print axioms SentServerHello.helloReplyWith

/-- Spec done check 2, sender side: `SentServerHello.helloReplyWith` with
the EncryptedExtensions not yet sent taken as the minimal one
(`minimalEncryptedExtensions`: empty over a byte stream). -/
theorem SentServerHello.helloReplyOk {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {sh : ServerHello} (supported : Supported w k cfg) (server : cfg.side = .server)
    (decodes : ∀ e ∈ (helloOf c).exts, interpreted e.etype = true →
      (w.extension .ch e.etype e.data).isSome)
    (retryDecodes : ∀ hrr, c.retry = some hrr → ∀ e ∈ hrr.exts, interpreted e.etype = true →
      (w.extension .hrr e.etype e.data).isSome)
    (generated : Generated k c)
    (notRetry : sh.random ≠ w.retryRandom)
    (checked : Good (handshakeChecks w k cfg c .server (.serverHello sh)))
    (sent : SenderChecks w k cfg c.nowMs c .server (.serverHello sh))
    (encodable : w.encodable (.serverHello sh))
    (quicHello : cfg.transport = .quic → Has (helloOf c).exts 57) :
    Tls.ServerReplyOk (answerPolicy w k cfg supported.records c (selectedIndex w sh)) c.retry
      (helloOf c) (.hello sh (minimalEncryptedExtensions cfg)) :=
  SentServerHello.helloReplyWith supported server decodes retryDecodes generated notRetry checked
    sent encodable none false _ (minimalEncryptedExtensionsOk _ _ quicHello)

#print axioms SentServerHello.helloReplyOk


/-- What a step that sends the ServerHello `sh` (not a HelloRetryRequest)
checked, in the state before it, whether it goes alone or as a flight of
one, when its selected binder validates (otherwise the step aborts,
`Step.badBinder`). -/
theorem Step.serverHelloChecked {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {i : Input}
    {effects : List Effect} {sh : ServerHello} (step : Step w k cfg c i d effects)
    (sends : i = .send (.serverHello sh) ∨ i = .sendFlight [.serverHello sh])
    (sb : SelectedBinder w k cfg c.nowMs c (helloOf c) sh) :
    c.failed = false ∧ (∃ phase, nextPhase w c cfg.side (.serverHello sh) = some phase) ∧
    Good (handshakeChecks w k cfg c cfg.side (.serverHello sh)) ∧
    SenderChecks w k cfg c.nowMs c cfg.side (.serverHello sh) ∧
    w.encodable (.serverHello sh) := by
  rcases sends with h | h <;> rw [h] at step
  · cases step with
    | send _ _ _ _ running _ _ order checked sent encodable _ =>
      exact ⟨running, ⟨_, order⟩, checked, sent, encodable⟩
    | invalidSelectedBinder _ _ _ _ _ _ _ _ _ _ _ bad _ => exact absurd sb bad
  · cases step with
    | sendFlight _ _ _ _ _ running _ _ flight _ =>
      cases flight with
      | last _ _ _ order checked sent encodable => exact ⟨running, ⟨_, order⟩, checked, sent, encodable⟩
      | more _ _ _ _ _ _ _ _ _ _ _ rest => cases rest
    | invalidSelectedBinderFlight _ _ _ _ _ _ _ _ _ _ _ bad _ => exact absurd sb bad

/-- Spec done check 2, the ServerHello case of `Tls.ServerReplyOk` at run
level (RFC 8446 sections 4.1.1, 4.1.3, 4.1.4, 4.2, 4.2.1, 4.2.3, 4.2.8,
4.2.8.1, 4.2.8.2, 4.2.9, 4.2.10, 4.2.11 and 4.2.11.2, RFC 7301 section
3.2): when step `n` of a run sends a ServerHello that is not a
HelloRetryRequest (alone or as a flight of one) and its selected binder
validates, it answers the history's last ClientHello with a reply
`Tls.ServerReplyOk` allows, for the history's retry and the engine's server
policy at step `n` selecting the ServerHello's PSK, with the
EncryptedExtensions not yet sent taken as the minimal one (empty over a byte
stream). Nothing about the state is
assumed. When the selected binder fails, the step aborts instead
(`LabeledRun.badBinderReplyOk`). -/
theorem LabeledRun.helloReplyOk {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) (pskLimits : PskLimits cfg) {n : Nat} {sh : ServerHello}
    (input : r.inputs n = .send (.serverHello sh) ∨ r.inputs n = .sendFlight [.serverHello sh])
    (notRetry : sh.random ≠ w.retryRandom)
    (sb : SelectedBinder w k cfg (r.states n).nowMs (r.states n) (helloOf (r.states n)) sh) :
    ∃ ch, (Tls.historyClientHellos (hist (r.trace n))).getLast? = some ch ∧
      Tls.ServerReplyOk (answerPolicy w k cfg r.supported.records (r.states n) (selectedIndex w sh))
        (Tls.historyRetry (hist (r.trace n))) ch (.hello sh (minimalEncryptedExtensions cfg)) := by
  obtain ⟨running, ⟨_, order⟩, checked, sent, encodable⟩ := (r.step n).serverHelloChecked input sb
  obtain ⟨server, answer, _⟩ := nextPhase_serverHello order
  rw [server] at checked sent
  have run := (r.agree pskLimits n).running running
  obtain ⟨ch, hello⟩ := Option.isSome_iff_exists.mp
    (run.helloPhase (by rw [answer]; exact fun h => by cases h))
  have helloIs : helloOf (r.states n) = ch := by simp [helloOf, hello]
  have retryDecodes : ∀ hrr, (r.states n).retry = some hrr → ∀ e ∈ hrr.exts,
      interpreted e.etype = true → (w.extension .hrr e.etype e.data).isSome := by
    intro hrr h
    obtain ⟨_, _, _, facts⟩ := run.retryOk hrr h
    exact facts.2.1.fact (a := 50) (by simp [extChecks])
  have generated : Generated k (r.states n) := fun p hp => (r.toRun.sharesGenerated n p hp).2
  refine ⟨ch, run.hello.symm.trans hello, ?_⟩
  rw [← run.retry_eq r.supported.retryRandom, ← helloIs]
  exact SentServerHello.helloReplyOk r.supported server
    (by rw [helloIs]; exact run.helloDecodes ch hello) retryDecodes generated notRetry checked sent
    encodable (by rw [helloIs]; exact run.helloQuic ch hello)

#print axioms LabeledRun.helloReplyOk

end TlsEngine
