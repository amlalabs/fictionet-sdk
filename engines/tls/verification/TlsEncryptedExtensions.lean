import TlsServerHello
import TlsTranscript

/-! # The engine's EncryptedExtensions meet `Tls.ServerReplyOk`

Spec done check 2, the EncryptedExtensions case of
`Tls.SentHandshakeEventOk` (RFC 8446 sections 4.3.1 and 4.2.10, RFC 6066
section 3, RFC 7301 section 3). The protocol checks the EncryptedExtensions
together with the ServerHello it follows: the pair must be a reply
`Tls.ServerReplyOk` allows to the last ClientHello.

- While the server waits to send EncryptedExtensions, the state holds the
  log's last ServerHello and what `installHandshake` set from it
  (`HeldHello`, part of the replay invariant `Replays`).
- That ServerHello was sent by an earlier step `m` of the run, found by
  searching the log back to the step that added it
  (`LabeledRun.eventStep`); at a server only a local send puts a server
  message in the log (`StepL.serverHelloSent`).
- The EncryptedExtensions the engine sends meets
  `Tls.EncryptedExtensionsOk` under the engine's server policy at step `m`
  (`SentEncryptedExtensions.ok`), so `SentServerHello.helloReplyWith` gives
  the reply (`LabeledRun.encryptedExtensionsReplyOk`).
-/

namespace TlsEngine

/-! ## The step that added an event to the log -/

/-- The event at index `i` of a run's handshake log was added by step `m`:
the log before step `m` is shorter than `i + 1`, and step `m`'s events hold
it at the offset past that log. The log after step `m` is a prefix of the
log at `n`. -/
theorem LabeledRun.eventStep {w : Codec} {k : Crypto} {cfg : Config} (r : LabeledRun w k cfg) :
    ∀ {n i : Nat} {e : Tls.HandshakeEvent}, (hist (r.trace n))[i]? = some e →
      ∃ m, m < n ∧ (hist (r.trace m)).length ≤ i ∧
        (obsEvents (r.labels m))[i - (hist (r.trace m)).length]? = some e ∧
        hist (r.trace m) ++ obsEvents (r.labels m) <+: hist (r.trace n)
  | 0, i, e, h => by
    simp [LabeledRun.trace, hist, Tls.runtimeHistory] at h
  | n + 1, i, e, h => by
    have succ : hist (r.trace (n + 1)) = hist (r.trace n) ++ obsEvents (r.labels n) := by
      rw [r.trace_succ, hist_pushAll]
    rw [succ] at h ⊢
    by_cases lt : i < (hist (r.trace n)).length
    · rw [List.getElem?_append_left lt] at h
      obtain ⟨m, hm, le, at_, pre⟩ := r.eventStep h
      exact ⟨m, by omega, le, at_, pre.trans (List.prefix_append _ _)⟩
    · rw [List.getElem?_append_right (by omega)] at h
      exact ⟨n, by omega, by omega, h, List.prefix_refl _⟩

#print axioms LabeledRun.eventStep

/-! ## Server flights -/

/-- The events a local flight logs: its messages, in order. -/
theorem LocalFlightL.events {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect} {obs : List Obs}
    (flight : LocalFlightL w k cfg c messages d effects obs) :
    obsEvents obs = messages.map (messageEvent cfg.side) := by
  induction flight with
  | last c m => exact committed_events w cfg c cfg.side m
  | more c d m rest phase effects obs _ _ _ _ _ _ ih =>
    rw [List.map_cons, ← ih, ← List.singleton_append, ← committed_events w cfg c cfg.side m]
    unfold obsEvents
    rw [List.filterMap_append]

/-- Every message of a local flight is sent from a phase at least as late
as the flight's first (section 4: only a HelloRetryRequest lowers the rank,
and it ends its flight). -/
theorem LocalFlight.ranked {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect}
    (flight : LocalFlight w k cfg c messages d effects) :
    ∀ x ∈ messages, ∃ (c' : State) (p : Phase), c.phase.rank ≤ c'.phase.rank ∧
      nextPhase w c' cfg.side x = some p := by
  induction flight with
  | last c m phase order =>
    intro x mem
    rw [List.mem_singleton.mp mem]
    exact ⟨c, phase, Nat.le_refl _, order⟩
  | more c d m rest phase effects nb order _ _ _ _ ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨c, phase, Nat.le_refl _, order⟩
    · obtain ⟨c', p, le, order'⟩ := ih x mem
      have kept : ¬ resetsTranscript w m := by
        cases m <;> simp_all [resetsTranscript, boundaryMessage]
      have up := (rank_of_order order kept).1
      rw [commitMessage_phase] at le
      exact ⟨c', p, Nat.le_trans up le, order'⟩

/-- RFC 8446 sections 4 and 4.6.1: a server message that does not end a key
epoch (EncryptedExtensions, CertificateRequest, Certificate,
CertificateVerify and NewSessionTicket) leads past the phase that waits for
EncryptedExtensions, or to it only when it is EncryptedExtensions. A
NewSessionTicket keeps the phase, but only after the server's Finished. -/
theorem serverNonBoundary_rank {w : Codec} {c : State} {m : Body} {p : Phase}
    (shape : Shape c) (nb : boundaryMessage m = false) (order : nextPhase w c .server m = some p) :
    3 ≤ p.rank ∧ ((∃ es, m = .encryptedExtensions es) ∨ 4 ≤ p.rank) := by
  cases m with
  | encryptedExtensions es =>
    obtain ⟨_, _, rfl⟩ := nextPhase_encryptedExtensions order
    exact ⟨by decide, Or.inl ⟨es, rfl⟩⟩
  | certificateRequest cr =>
    rcases (nextPhase_certificateRequest order).2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact ⟨by simp [Phase.rank], Or.inr (by simp [Phase.rank])⟩
  | certificate cert =>
    rcases nextPhase_certificate order with ⟨_, _, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨by simp [Phase.rank], Or.inr (by simp [Phase.rank])⟩
    · cases h
    · cases h
  | certificateVerify cv =>
    rcases nextPhase_certificateVerify order with ⟨_, _, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨by simp [Phase.rank], Or.inr (by simp [Phase.rank])⟩
    · cases h
    · cases h
  | newSessionTicket t =>
    obtain ⟨_, rfl, flags⟩ := nextPhase_newSessionTicket order
    have late : 8 ≤ c.phase.rank := by
      rcases flags with f | ⟨f, _⟩
      · rw [shape.clientDone.mp f]; decide
      · rcases shape.serverDone.mp f with h | h | h | h | h <;> rw [h] <;> decide
    exact ⟨by omega, Or.inr (by omega)⟩
  | _ => simp [boundaryMessage] at nb

/-- RFC 8446 sections 4.1.3 and 5.1: a ServerHello ends its key epoch, and
nothing a server sends before it in one flight leaves the phase that
answers the ClientHello. A server flight that carries a ServerHello is that
ServerHello alone. -/
theorem LocalFlight.serverHelloOnly {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect}
    (flight : LocalFlight w k cfg c messages d effects) (server : cfg.side = .server)
    (shape : Shape c) {sh : ServerHello} (mem : .serverHello sh ∈ messages) :
    messages = [.serverHello sh] := by
  cases flight with
  | last _ m _ _ =>
    simp only [List.mem_singleton] at mem
    rw [mem]
  | more _ _ m rest p _ nb order _ _ _ rest' =>
    rcases List.mem_cons.mp mem with h | h
    · subst h; simp [boundaryMessage] at nb
    · rw [server] at order
      have high := (serverNonBoundary_rank shape nb order).1
      obtain ⟨c', q, le, order'⟩ := rest'.ranked _ h
      rw [commitMessage_phase] at le
      rw [server] at order'
      have := (nextPhase_serverHello order').2.1
      rw [this] at le
      have two : Phase.answerHello.rank = 2 := rfl
      omega

/-- RFC 8446 sections 4 and 4.3.1: in a server flight, EncryptedExtensions
can only come first. -/
theorem LocalFlight.encryptedExtensionsFirst {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {messages : List Body} {effects : List Effect}
    (flight : LocalFlight w k cfg c messages d effects) (server : cfg.side = .server)
    (shape : Shape c) {ee : List Extension} (mem : .encryptedExtensions ee ∈ messages) :
    ∃ rest, messages = .encryptedExtensions ee :: rest := by
  cases flight with
  | last _ m _ _ =>
    simp only [List.mem_singleton] at mem
    exact ⟨[], by rw [mem]⟩
  | more _ _ m rest p _ nb order _ _ _ rest' =>
    rcases List.mem_cons.mp mem with h | h
    · exact ⟨rest, by rw [h]⟩
    · rw [server] at order
      obtain ⟨_, later⟩ := serverNonBoundary_rank shape nb order
      obtain ⟨c', q, le, order'⟩ := rest'.ranked _ h
      rw [commitMessage_phase] at le
      rw [server] at order'
      have := (nextPhase_encryptedExtensions order').2.1
      rw [this] at le
      have three : Phase.encryptedExtensions.rank = 3 := rfl
      rcases later with ⟨es, rfl⟩ | later
      · obtain ⟨_, _, rfl⟩ := nextPhase_encryptedExtensions order
        have four : Phase.serverAuth.rank = 4 := rfl
        omega
      · omega

/-! ## The step that sent a server's ServerHello -/

/-- An input that sends the ServerHello `sh`: on its own, or as a flight of
one message (`LocalFlight.serverHelloOnly`). -/
def SendsServerHello (i : Input) (sh : ServerHello) : Prop :=
  i = .send (.serverHello sh) ∨ i = .sendFlight [.serverHello sh]

/-- An input that sends the EncryptedExtensions `ee`: on its own, or in a
flight (where it comes first, `LocalFlight.encryptedExtensionsFirst`). -/
def SendsEncryptedExtensions (i : Input) (ee : List Extension) : Prop :=
  i = .send (.encryptedExtensions ee) ∨
    ∃ messages, i = .sendFlight messages ∧ .encryptedExtensions ee ∈ messages

theorem obsEvents_mem {e : Tls.HandshakeEvent} {obs : List Obs} (mem : e ∈ obsEvents obs) :
    Obs.handshake e ∈ obs := by
  unfold obsEvents at mem
  obtain ⟨o, ho, oe⟩ := List.mem_filterMap.mp mem
  cases o <;> simp at oe
  subst oe
  exact ho

/-- RFC 8446 section 4.1.3: at a server, a step whose log events include a
ServerHello sent it, alone or as a flight of one, and logged only it. Its
checks held in the state before it, so the selected binder validated (a
step whose binder fails aborts and logs no message). -/
theorem StepL.serverHelloSent {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {input : Input} {effects : List Effect} {obs : List Obs}
    (step : StepL w k cfg c input d effects obs) (server : cfg.side = .server)
    (shape : c.failed = false → Shape c) {sh : ServerHello}
    (mem : ⟨true, .serverHello sh⟩ ∈ obsEvents obs) :
    SendsServerHello input sh ∧ obsEvents obs = [⟨true, .serverHello sh⟩] ∧
      c.failed = false ∧ (∃ phase, nextPhase w c .server (.serverHello sh) = some phase) ∧
      Good (handshakeChecks w k cfg c .server (.serverHello sh)) ∧
      SenderChecks w k cfg c.nowMs c .server (.serverHello sh) ∧ w.encodable (.serverHello sh) := by
  have notPeer : ∀ obs' : List Obs, (∀ o ∈ obs', o.FromPeer cfg) →
      (⟨true, .serverHello sh⟩ : Tls.HandshakeEvent) ∉ obsEvents obs' := by
    intro obs' peer mem'
    have := peer _ (obsEvents_mem mem')
    simp [Obs.FromPeer, fromServerOf, server] at this
  rcases step.peer_or_sends with peer | ⟨m, rfl, rfl⟩ | ⟨messages, planned, semantic, rfl, flight⟩
  · exact absurd mem (notPeer obs peer)
  · rw [committed_events, server, messageEvent_server, List.mem_singleton] at mem
    cases mem
    cases step with
    | send _ _ _ _ running _ _ order checked sent encodable _ =>
      rw [server] at order checked sent
      exact ⟨Or.inl rfl, by rw [committed_events, server, messageEvent_server], running,
        ⟨_, order⟩, checked, sent, encodable⟩
    | invalidSelectedBinder _ _ _ _ _ _ _ _ _ _ _ _ _ abort =>
      exact absurd (by rw [committed_events, server, messageEvent_server]; exact
        List.mem_singleton_self _) (notPeer _ abort.fromPeer)
  · cases step with
    | sendFlight _ _ _ _ _ _ running _ _ flight' _ =>
      rw [flight.events, server, List.mem_map] at mem
      obtain ⟨x, hx, ex⟩ := mem
      rw [messageEvent_server] at ex
      cases ex
      have single := flight.flight.serverHelloOnly server (shape running) hx
      subst single
      cases flight with
      | last _ _ _ order checked sent encodable =>
        rw [server] at order checked sent
        exact ⟨Or.inr rfl, by rw [committed_events, server, messageEvent_server], running,
          ⟨_, order⟩, checked, sent, encodable⟩
      | more _ _ _ _ _ _ _ _ _ _ _ _ rest => cases rest
    | invalidSelectedBinderFlight _ _ _ _ _ _ _ _ _ _ _ _ _ abort =>
      exact absurd mem (notPeer _ abort.fromPeer)

#print axioms StepL.serverHelloSent

/-- What a step that sends the EncryptedExtensions `ee` checked, in the
state before it. -/
theorem Step.encryptedExtensionsChecked {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {i : Input} {effects : List Effect} {ee : List Extension} (step : Step w k cfg c i d effects)
    (sends : SendsEncryptedExtensions i ee) (shape : c.failed = false → Shape c) :
    c.failed = false ∧ (∃ phase, nextPhase w c cfg.side (.encryptedExtensions ee) = some phase) ∧
    Good (handshakeChecks w k cfg c cfg.side (.encryptedExtensions ee)) ∧
    SenderChecks w k cfg c.nowMs c cfg.side (.encryptedExtensions ee) ∧
    w.encodable (.encryptedExtensions ee) := by
  rcases sends with rfl | ⟨messages, rfl, mem⟩
  · cases step with
    | send _ _ _ _ running _ _ order checked sent encodable _ =>
      exact ⟨running, ⟨_, order⟩, checked, sent, encodable⟩
  · cases step with
    | sendFlight _ _ _ _ _ running _ _ flight _ =>
      have server : cfg.side = .server := by
        obtain ⟨c', p, _, order⟩ := flight.ranked _ mem
        exact (nextPhase_encryptedExtensions order).1
      obtain ⟨rest, rfl⟩ := flight.encryptedExtensionsFirst server (shape running) mem
      cases flight with
      | last _ _ _ order checked sent encodable => exact ⟨running, ⟨_, order⟩, checked, sent, encodable⟩
      | more _ _ _ _ _ _ _ order checked sent encodable _ =>
        exact ⟨running, ⟨_, order⟩, checked, sent, encodable⟩
    | invalidSelectedBinderFlight => simp at mem

/-! ## The EncryptedExtensions the engine sends -/

/-- RFC 7301 section 3.1: the protocol an EncryptedExtensions selects, as
the engine reads it (`applyMessage` saves it as `selectedAlpn`). -/
def eeAlpn (w : Codec) (es : List Extension) : Option Bytes :=
  match (findExt es 16).bind (w.extension .ee 16) with
  | some (.protocols [n]) => some n
  | _ => none

/-- RFC 8446 section 4.2: the extension types with a valid
EncryptedExtensions body are in scope and allowed there by the table. -/
theorem extBodyValid_ee {t : UInt16} {d : Bytes} (h : Tls.ExtBodyValid .ee t d) :
    Tls.InScope t ∧ Tls.AllowedIn .ee t := by
  have types : t = 0 ∨ t = 10 ∨ t = 16 ∨ t = 19 ∨ t = 20 ∨ t = 42 := by
    unfold Tls.ExtBodyValid at h
    simp only [reduceCtorEq, false_and, and_false, false_or, or_false, true_and, or_self] at h
    simp only [Tls.ExtType.serverName, Tls.ExtType.supportedGroups, Tls.ExtType.alpn,
      Tls.ExtType.clientCertificateType, Tls.ExtType.serverCertificateType,
      Tls.ExtType.earlyData] at h
    rcases h with ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  rcases types with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by unfold Tls.InScope; decide, by unfold Tls.AllowedIn; decide⟩

/-- An interpreted extension that is present decodes, at the place the
checks name. -/
theorem decodedAt {w : Codec} {p : Place} {es : List Extension}
    (ok : ∀ e ∈ es, interpreted e.etype = true → (w.extension p e.etype e.data).isSome)
    {t : UInt16} (it : interpreted t = true) {d : Bytes} (found : findExt es t = some d) :
    ∃ v, w.extension p t d = some v := by
  obtain ⟨e, he, hd⟩ := Option.map_eq_some_iff.mp found
  subst hd
  have et : e.etype = t := by simpa using List.find?_some he
  subst et
  exact Option.isSome_iff_exists.mp (ok e (List.mem_of_find?_eq_some he) it)

/-- RFC 7301 section 3.1: an EncryptedExtensions whose application protocol
list decodes to `ns` selects that list as the engine reads it. -/
theorem protocols_ee {w : Codec} (ext : CodecExtensions w) {es : List Extension}
    (ok : ∀ e ∈ es, interpreted e.etype = true → (w.extension .ee e.etype e.data).isSome)
    {ns : List Bytes} (ev : ExtIs w es 16 (.protocols ns)) :
    (findExt es 16).bind (w.extension .ee 16) = some (.protocols ns) := by
  obtain ⟨d, found, dec⟩ := ev
  obtain ⟨v, hv⟩ := decodedAt ok rfl found
  have pv := ext.sound _ _ _ _ rfl hv
  have pn := (ext.sound _ _ _ _ rfl dec).2.2
  rw [found, Option.bind_some, hv]
  cases v <;> simp [ExtValue.Parses] at pv
  rw [Tls.protocolNameListG_prefixFree.unique pv pn]

/-- Spec done check 2, sender side: RFC 8446 sections 4.2, 4.2.10 and
4.3.1, RFC 6066 section 3, RFC 7250 section 4.2 and RFC 7301 sections 3.1
and 3.2. The EncryptedExtensions an engine server sends in state `c'`
(its checks and sender checks hold, and it is encodable) meets
`Tls.EncryptedExtensionsOk` for the ServerHello `sh` it follows, under the
engine's server policy in the state `c` that sent `sh`, with the protocol
the EncryptedExtensions selects (`eeAlpn`) and early data accepted exactly
when it carries early_data. The hypotheses are what the run keeps from `c`
to `c'`: the same ClientHello, and the PSK index, cipher suite and PSK
`installHandshake` set from `sh` (`HeldHello`); and what `sh`'s checks
established of its PSK. -/
theorem SentEncryptedExtensions.ok {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) {c c' : State} {sh : ServerHello} {ee : List Extension}
    (sameHello : c'.hello = c.hello) (sel : c'.selectedPsk = selectedIndex w sh)
    (suiteIs : c'.suite = sh.cipherSuite)
    (pskIs : c'.psk = (selectedPsk w cfg (helloOf c) sh).map fun p => { p with secret := [] })
    (pskOk : ∀ i, selectedIndex w sh = some i →
      ∃ p identity, selectedIdentity w (helloOf c) i = some identity ∧
        pskByIdentity cfg identity.identity = some p ∧
        (k.suite sh.cipherSuite).map SuiteInfo.hash = some p.hash)
    (checked : Good (eeChecks w cfg c'.nowMs c' ee))
    (sent : SenderChecks w k cfg c'.nowMs c' .server (.encryptedExtensions ee))
    (encodable : w.encodable (.encryptedExtensions ee)) :
    Tls.EncryptedExtensionsOk (answerPolicy w k cfg supported.records c (selectedIndex w sh))
      (helloOf c) sh.cipherSuite (keyChoiceOf w sh) (eeAlpn w ee) (findExt ee 42).isSome ee := by
  have ext := supported.codecExtensions
  have hello : helloOf c' = helloOf c := by simp only [helloOf, sameHello]
  have nodup := checked.fact (P := (extTypes ee).Nodup) (a := 47) (by simp [eeChecks, extChecks])
  have decodes := checked.fact (P := ∀ e ∈ ee, interpreted e.etype = true →
    (w.extension .ee e.etype e.data).isSome) (a := 50) (by simp [eeChecks, extChecks])
  have resp := checked.fact (P := Responses (helloOf c').exts ee false) (a := 110)
    (by simp [eeChecks, extChecks])
  have earlyP := checked.fact (P := Has ee 42 → EarlyParameters w cfg c'.nowMs c' ee) (a := 47)
    (by simp [eeChecks])
  have certP := checked.fact (P := ∀ t ∈ ([19, 20] : List UInt16), ∀ kind,
      ExtIs w ee t (.certificateType kind) →
      (kind = 0 ∨ kind = 2) ∧ ∃ kinds,
        ExtIs w (helloOf c').exts t (.certificateTypes kinds) ∧ kind ∈ kinds) (a := 47)
    (by simp [eeChecks])
  have alpnP := checked.fact (P := ∀ ns, ExtIs w ee 16 (.protocols ns) → ∃ n offeredNames,
      ns = [n] ∧ ExtIs w (helloOf c').exts 16 (.protocols offeredNames) ∧ n ∈ offeredNames)
    (a := 47) (by simp [eeChecks])
  rw [hello] at resp certP alpnP
  obtain ⟨bodies, quicSent, alpnCfg, _, _, replay⟩ := sent
  -- the protocol the EncryptedExtensions selects
  have alpnOf : ∀ n, ExtIs w ee 16 (.protocols [n]) → eeAlpn w ee = some n := by
    intro n ev
    simp [eeAlpn, protocols_ee ext decodes ev]
  have alpnNone : ¬ Has ee 16 → eeAlpn w ee = none := by
    intro no
    have : findExt ee 16 = none := by simpa [Has] using no
    simp [eeAlpn, this]
  refine ⟨by simpa [Tls.Body.syn] using encodable.1, nodup, ?_, ?_, ?_, ?_, ?_,
    has_iff ee 42, ?_⟩
  · -- certificate types: offered, X.509 or raw public key
    intro t a ht hIs
    have it : interpreted t = true := by
      rcases ht with rfl | rfl <;> rfl
    have mem : t ∈ ([19, 20] : List UInt16) := by
      rcases ht with rfl | rfl <;> simp [Tls.ExtType.clientCertificateType,
        Tls.ExtType.serverCertificateType]
    obtain ⟨d, found, pa⟩ := hIs
    obtain ⟨v, hv⟩ := decodedAt decodes it found
    have pv := ext.sound _ _ _ _ it hv
    have t1920 : t = 19 ∨ t = 20 := by
      simpa [Tls.ExtType.clientCertificateType, Tls.ExtType.serverCertificateType] using ht
    obtain ⟨kind, rfl, pk⟩ : ∃ kind, v = .certificateType kind ∧ Tls.certificateTypeG.Parses d kind := by
      cases v <;> simp only [ExtValue.Parses] at pv <;>
        first
        | exact ⟨_, rfl, pv.2.2⟩
        | (exfalso; rcases t1920 with rfl | rfl <;> simp at pv)
    have same : a = kind := by
      have e1 := pa.2
      have e2 := pk.2
      simp only [Tls.certificateTypeG, Tls.u8] at e1 e2
      rw [← e2] at e1
      simpa using e1
    subst same
    have ev : ExtIs w ee t (.certificateType a) := ⟨d, found, ext.context _ _ _ _ it hv⟩
    obtain ⟨kindOk, kinds, ek, inKinds⟩ := certP t mem a ev
    exact ⟨by simpa [Tls.CertificateType.x509, Tls.CertificateType.rawPublicKey] using kindOk,
      kinds, ExtIs.proto ext ek it (fun _ pv => pv.2.2), inKinds⟩
  · -- the engine does not use the server name
    intro h
    simp [answerPolicy] at h
  · -- responses with valid bodies
    intro e he
    refine ⟨?_, (bodies e he).imp id
      (fun b => ⟨(extBodyValid_ee b).1, (extBodyValid_ee b).2, b⟩)⟩
    rcases resp e he with h | ⟨h, _⟩
    · exact h
    · cases h
  · -- RFC 9001 section 8.2: quic_transport_parameters exactly over QUIC
    exact quicSent.trans (has_iff _ _)
  · -- the selected application protocol
    cases hn : eeAlpn w ee with
    | some n =>
      obtain ⟨d, found, dec⟩ : ∃ d, findExt ee 16 = some d ∧
          w.extension .ee 16 d = some (.protocols [n]) := by
        unfold eeAlpn at hn
        split at hn
        · rename_i n' h
          cases hn
          obtain ⟨d, found, dec⟩ := Option.bind_eq_some_iff.mp h
          exact ⟨d, found, dec⟩
        · cases hn
      have ev : ExtIs w ee 16 (.protocols [n]) := ⟨d, found, ext.context _ _ _ _ rfl dec⟩
      obtain ⟨n', offeredNames, same, eo, mem⟩ := alpnP [n] ev
      simp only [List.cons.injEq, and_true] at same
      subst same
      exact ⟨ExtIs.proto ext ev rfl (fun _ pv => pv.2.2),
        ⟨offeredNames, ExtIs.proto ext eo rfl (fun _ pv => pv.2.2), mem⟩,
        alpnCfg [n] ev n (List.mem_singleton_self _),
        supported.greaseFree.2.2 n (alpnCfg [n] ev n (List.mem_singleton_self _))⟩
    | none =>
      intro has
      obtain ⟨d, found⟩ := Option.isSome_iff_exists.mp ((has_iff _ _).mpr has)
      obtain ⟨v, hv⟩ := decodedAt decodes (t := 16) rfl found
      have pv := ext.sound _ _ _ _ rfl hv
      cases v <;> simp [ExtValue.Parses] at pv
      rename_i ns
      have ev : ExtIs w ee 16 (.protocols ns) := ⟨d, found, ext.context _ _ _ _ rfl hv⟩
      obtain ⟨n', _, rfl, _, _⟩ := alpnP ns ev
      rw [alpnOf n' ev] at hn
      cases hn
  · -- early data: the first PSK, selected, with its own parameters
    intro hearly
    have has : Has ee 42 := hearly
    obtain ⟨_, _, sel0, chEarly, p, cpsk, limitPos, pSuite, alpnMatch, _⟩ := earlyP has
    have idx0 : selectedIndex w sh = some 0 := sel.symm.trans sel0
    obtain ⟨q, identity, hsel, byId, hashEq⟩ := pskOk 0 idx0
    have knownAt : knownPsk w cfg (helloOf c) 0 = some q := by
      simp [knownPsk, hsel, byId]
    have selQ : selectedPsk w cfg (helloOf c) sh = some q := by
      simp [selectedPsk, idx0, hsel, byId]
    rw [pskIs, selQ] at cpsk
    simp only [Option.map_some, Option.some.injEq] at cpsk
    subst cpsk
    have qSuite : q.suite = sh.cipherSuite := pSuite.trans suiteIs
    have qAlpn : q.alpn = eeAlpn w ee := by
      revert alpnMatch
      cases hq : q.alpn with
      | none => intro no; exact (alpnNone no).symm
      | some n => intro ev; exact (alpnOf n ev).symm
    obtain ⟨o, eo, hid⟩ := selectedIdentity_some hsel
    have offered : Tls.OfferedPsksOf (helloOf c) o := ExtIs.proto ext eo rfl (fun _ pv => pv.2.2)
    have sameId : q.identity = identity.identity := (pskByIdentity_identity byId).1
    have ticketHash : q.external = false → (k.suite q.suite).map SuiteInfo.hash = some q.hash :=
      fun _ => by rw [qSuite]; exact hashEq
    have infoIs := originAt_info c.nowMs supported.records.suiteHash ticketHash
    have params : ∃ limit, (originAt c.nowMs q).EarlyParameters sh.cipherSuite (eeAlpn w ee) limit := by
      cases hx : q.external with
      | true =>
        refine ⟨none, ?_⟩
        simp [originAt, hx, Tls.PskOrigin.EarlyParameters, limitPos, qSuite, qAlpn]
      | false =>
        refine ⟨some (UInt32.ofNat q.earlyLimit), ?_⟩
        simp only [originAt, hx, Bool.false_eq_true, ite_false, Tls.PskOrigin.EarlyParameters]
        refine ⟨qSuite.symm, qAlpn.symm, UInt32.ofNat q.earlyLimit,
          ⟨Tls.u32 (UInt32.ofNat q.earlyLimit), ?_, trivial, ?_⟩, rfl⟩
        · simp [Tls.findExt, Tls.ExtType.earlyData]
        · simp [Tls.earlyDataNST, Tls.u32G]
    obtain ⟨limit, ep⟩ := params
    have fresh : ¬ (answerPolicy w k cfg supported.records c (selectedIndex w sh)).apparentReplay
        (helloOf c) := by
      change ¬ cfg.replay.apparent (helloOf c) = true
      rw [← hello, replay has]
      exact Bool.false_ne_true
    refine ⟨fresh, by rw [← hello]; exact (has_iff _ _).mp chEarly, ?_,
      ⟨originAt c.nowMs q, limit, by simp [knownAt], ep⟩,
      originAt c.nowMs q, o, identity, _, by simp [answerPolicy, knownAt], offered,
      by rw [List.head?_eq_getElem?]; exact hid,
      by rw [originAt_identity, sameId], infoIs, by simp [answerPolicy, knownAt]⟩
    unfold keyChoiceOf
    rw [idx0]
    cases selectedShare w sh <;> rfl

#print axioms SentEncryptedExtensions.ok

/-! ## The connection's fixed primitives -/

/-- RFC 8446 sections 4.2.10, 4.2.11.2, 7.1 and 8.3: a protocol handshake
environment that agrees with an engine server: its hash functions are the
crypto services, and the PSKs it knows by identity are the configured ones
(`pskByIdentity`), with their hashes, binder keys (section 7.1) and stored
tickets (`ticketStore`). -/
structure EngineEnvironment (w : Codec) (k : Crypto) (cfg : Config)
    (env : Tls.HandshakeEnvironment) : Prop where
  hashFns : env.hashFns = fun h => ⟨k.hash h, k.hmac h, fun s l c n => expandLabel w k h s l c n⟩
  knownPskHash : env.knownPskHash = fun identity => (pskByIdentity cfg identity).map Psk.hash
  knownPskTicket : env.knownPskTicket = ticketStore cfg
  binderKey : env.binderKey =
    fun identity => ((pskByIdentity cfg identity).map (binderKeyOf w k)).getD []
  /-- Section 4.2.11.2: the hash a client binds to a PSK it offers is the
  configured PSK's. -/
  clientPskHash : ∀ identity p, pskByIdentity cfg identity = some p →
    env.clientPskHash identity = p.hash
  /-- RFC 8446 section 4.2.2: the engine keeps its state across a
  HelloRetryRequest; it has no stateless retry mode. -/
  statelessServer : env.statelessServer = false

/-- The protocol handshake environment of an engine: `base` with the
engine's hash functions, PSK knowledge, transport and retry mode. Its other fields (certificates,
signatures, recognition, early-data traffic) are `base`'s. -/
def engineEnvironment (w : Codec) (k : Crypto) (cfg : Config) (services : RecordServicesOk w k)
    (base : Tls.HandshakeEnvironment) : Tls.HandshakeEnvironment :=
  { base with
    hashFns := fun h => ⟨k.hash h, k.hmac h, fun s l c n => expandLabel w k h s l c n⟩
    hashFnsValid := fun h => ⟨services.hashLength h, services.hmacLength h,
      fun _ _ _ _ _ => services.expandLength _ _ _ _⟩
    knownPskHash := fun identity => (pskByIdentity cfg identity).map Psk.hash
    knownPskTicket := ticketStore cfg
    binderKey := fun identity => ((pskByIdentity cfg identity).map (binderKeyOf w k)).getD []
    clientPskHash := fun identity => ((pskByIdentity cfg identity).map Psk.hash).getD
      (base.clientPskHash identity)
    transport := cfg.transport
    quicCapable := cfg.quicCapable
    statelessServer := false }

/-- The client PSK hash of `engineEnvironment`. -/
theorem engineEnvironment_clientPskHash {w : Codec} {k : Crypto} {cfg : Config}
    {services : RecordServicesOk w k} {base : Tls.HandshakeEnvironment} (identity : Bytes)
    (p : Psk) (h : pskByIdentity cfg identity = some p) :
    (engineEnvironment w k cfg services base).clientPskHash identity = p.hash := by
  show ((pskByIdentity cfg identity).map Psk.hash).getD _ = p.hash
  rw [h]
  rfl

theorem engineEnvironment_agrees (w : Codec) (k : Crypto) (cfg : Config)
    (services : RecordServicesOk w k) (base : Tls.HandshakeEnvironment) :
    EngineEnvironment w k cfg (engineEnvironment w k cfg services base) :=
  ⟨rfl, rfl, rfl, rfl, engineEnvironment_clientPskHash, rfl⟩

/-- Spec done check 2: RFC 8446 sections 4.1.2, 4.2.10, 4.2.11.1,
4.2.11.2 and 8.3. The engine's server policy for the ClientHello a running
engine holds is bound to the connection (`Tls.ServerPolicy.Bound`) in any
handshake environment that agrees with the engine: its PSK hashes, tickets
(aged to when the hello is answered) and binder keys are those of the
offered identities, and its binder transcript's prior messages are the
log's first ClientHello and HelloRetryRequest. -/
theorem Running.answerBound {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {tr : List Tls.RuntimeStep} (run : Running w k cfg c tr) (supported : Supported w k cfg)
    {env : Tls.HandshakeEnvironment} (agrees : EngineEnvironment w k cfg env)
    (holds : c.hello.isSome) (sel : Option Nat) :
    Tls.ServerPolicy.Bound env (hist tr) (helloOf c) (answerPolicy w k cfg supported.records c sel) := by
  have ext := supported.codecExtensions
  obtain ⟨ch, hello⟩ := Option.isSome_iff_exists.mp holds
  have helloIs : helloOf c = ch := by simp [helloOf, hello]
  have decodes := run.helloDecodes ch hello
  refine ⟨by rw [agrees.hashFns]; rfl, fun o offered i identity hid => ?_, ?_⟩
  · rw [helloIs] at offered
    have eo : ExtIs w ch.exts 41 (.offeredPsks o) :=
      extIs_of_proto ext decodes rfl Tls.offeredPsksG_prefixFree ExtValue.offeredPsks
        (fun d v pv => by
          cases v <;> simp [ExtValue.Parses] at pv ⊢
          exact pv) offered
    have known := knownPsk_of (cfg := cfg) eo hid
    rw [← helloIs] at eo
    refine ⟨?_, ?_, ?_⟩
    · simp [answerPolicy, helloIs, known, agrees.knownPskHash]
    · rw [answerPolicy_pskTicket eo hid, agrees.knownPskTicket]
    · simp [answerPolicy, helloIs, known, agrees.binderKey]
  · rw [← run.retry_eq supported.retryRandom]
    cases hr : c.retry with
    | none =>
      simp only [answerPolicy, hr]
      cases c.firstHello <;> rfl
    | some hrr =>
      obtain ⟨_, first, hfirst, _⟩ := run.retryOk hrr hr
      refine ⟨first, ?_, by simp [answerPolicy, hr, hfirst]⟩
      rw [← hfirst, run.firstHello]
      rfl

#print axioms Running.answerBound

/-- What a step asked to send a ServerHello needs of its state: the
connection runs and answers a ClientHello. -/
theorem Step.answering {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {i : Input}
    {effects : List Effect} {sh : ServerHello} (step : Step w k cfg c i d effects)
    (sends : SendsServerHello i sh) : c.failed = false ∧ c.phase = .answerHello := by
  rcases sends with rfl | rfl
  · cases step with
    | send _ _ _ _ running _ _ order => exact ⟨running, (nextPhase_serverHello order).2.1⟩
    | invalidSelectedBinder _ _ _ running _ _ phase => exact ⟨running, phase⟩
  · cases step with
    | sendFlight _ _ _ _ _ running _ _ flight _ =>
      cases flight with
      | last _ _ _ order => exact ⟨running, (nextPhase_serverHello order).2.1⟩
      | more _ _ _ _ _ _ _ _ _ _ _ rest => cases rest
    | invalidSelectedBinderFlight _ _ _ running _ _ phase => exact ⟨running, phase⟩

/-- Spec done check 2, the binding clause of the ServerHello case of
`Tls.SentHandshakeEventOk` (RFC 8446 sections 4.1.2, 4.2.10, 4.2.11.1,
4.2.11.2 and 8.3): when step `n` of a run is asked to send a ServerHello,
the engine's server policy at step `n`, whatever PSK it selects, is bound to
the history and its last ClientHello in every handshake environment that
agrees with the engine. With `LabeledRun.helloReplyOk`,
`LabeledRun.badBinderReplyOk` and `LabeledRun.retryReplyOk` this is the
ServerHello case's policy. -/
theorem LabeledRun.serverHelloBound {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) (pskLimits : PskLimits cfg) {n : Nat} {sh : ServerHello}
    (input : SendsServerHello (r.inputs n) sh) (sel : Option Nat) :
    ∃ ch, (Tls.historyClientHellos (hist (r.trace n))).getLast? = some ch ∧
      ∀ env, EngineEnvironment w k cfg env →
        (answerPolicy w k cfg r.supported.records (r.states n) sel).Bound env
          (hist (r.trace n)) ch := by
  obtain ⟨running, answering⟩ := (r.step n).answering input
  have run := (r.agree pskLimits n).running running
  obtain ⟨ch, hello⟩ := Option.isSome_iff_exists.mp
    (run.helloPhase (by rw [answering]; exact fun h => by cases h))
  have helloIs : helloOf (r.states n) = ch := by simp [helloOf, hello]
  refine ⟨ch, run.hello.symm.trans hello, fun env agrees => ?_⟩
  rw [← helloIs]
  exact run.answerBound r.supported agrees (by rw [hello]; rfl) sel

#print axioms LabeledRun.serverHelloBound

/-! ## The EncryptedExtensions of a run -/

/-- Spec done check 2, the EncryptedExtensions case of
`Tls.SentHandshakeEventOk` at run level (RFC 8446 sections 4.1.3, 4.2,
4.2.10, 4.2.11 and 4.3.1, RFC 6066 section 3, RFC 7250 section 4.2, RFC
7301 sections 3.1 and 3.2): when step `n` of a run sends EncryptedExtensions
`ee` (alone or in a flight), the history's last ClientHello `ch` and last
ServerHello `sh` are the ones the protocol pairs it with: `sh` is not a
HelloRetryRequest, an earlier step `m` sent and logged it while holding
`ch` as its last ClientHello, and `sh` with `ee` is a
reply `Tls.ServerReplyOk` allows to `ch`, for the history's retry and the
engine's server policy at step `m` selecting `sh`'s PSK. That is the policy
`LabeledRun.helloReplyOk` uses for the ServerHello event. In every
handshake environment that agrees with the engine, that policy is bound to
the history before `ee` (`Tls.ServerPolicy.Bound`). Nothing about the state
is assumed. -/
theorem LabeledRun.encryptedExtensionsReplyOk {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) (pskLimits : PskLimits cfg) {n : Nat} {ee : List Extension}
    (input : SendsEncryptedExtensions (r.inputs n) ee) :
    ∃ m sh ch, m < n ∧ SendsServerHello (r.inputs m) sh ∧
      (⟨true, .serverHello sh⟩ : Tls.HandshakeEvent) ∈ obsEvents (r.labels m) ∧
      (Tls.historyClientHellos (hist (r.trace m))).getLast? = some ch ∧
      (Tls.historyClientHellos (hist (r.trace n))).getLast? = some ch ∧
      (Tls.historyServerHellos (hist (r.trace n))).getLast? = some sh ∧ ¬ sh.IsRetry ∧
      (∀ env, EngineEnvironment w k cfg env →
        (answerPolicy w k cfg r.supported.records (r.states m) (selectedIndex w sh)).Bound env
          (hist (r.trace n)) ch) ∧
      Tls.ServerReplyOk (answerPolicy w k cfg r.supported.records (r.states m) (selectedIndex w sh))
        (Tls.historyRetry (hist (r.trace n))) ch (.hello sh ee) := by
  have shapeAt : ∀ j, (r.states j).failed = false → Shape (r.states j) :=
    fun j f => ((r.replays j).2 f).2.1
  obtain ⟨running, ⟨_, order⟩, checked, sent, encodable⟩ :=
    (r.step n).encryptedExtensionsChecked input (shapeAt n)
  obtain ⟨server, phaseEE, _⟩ := nextPhase_encryptedExtensions order
  rw [server] at checked sent
  obtain ⟨_, _, held⟩ := (r.replays n).2 running
  obtain ⟨sh, before, after, _, notRetry, split, noCh, noSh, sel, suiteIs, pskIs⟩ := held phaseEE
  -- the step that sent the ServerHello
  have at_ : (hist (r.trace n))[before.length]? = some ⟨true, .serverHello sh⟩ := by
    rw [split]; simp
  obtain ⟨m, lt, le, atM, pre⟩ := r.eventStep at_
  obtain ⟨sendsM, onlyM, runningM, ⟨_, orderM⟩, checkedM, sentM, encodableM⟩ :=
    (r.labeled m).serverHelloSent server (shapeAt m) (List.mem_of_getElem? atM)
  rw [onlyM] at atM pre
  have lenEq : (hist (r.trace m)).length = before.length := by
    cases h : before.length - (hist (r.trace m)).length with
    | zero => omega
    | succ j => rw [h] at atM; simp at atM
  have histM : hist (r.trace m) = before := by
    rw [split] at pre
    obtain ⟨t, ht⟩ := pre
    rw [List.append_assoc] at ht
    exact (List.append_inj ht lenEq).1
  -- the hellos of the log at `n` are those at `m`, and then `sh`
  have chEq : Tls.historyClientHellos (hist (r.trace n)) =
      Tls.historyClientHellos (hist (r.trace m)) := by
    unfold Tls.historyClientHellos at noCh ⊢
    rw [split, histM, List.filterMap_append, List.filterMap_cons, noCh]
    simp
  have shEq : Tls.historyServerHellos (hist (r.trace n)) =
      Tls.historyServerHellos (hist (r.trace m)) ++ [sh] := by
    unfold Tls.historyServerHellos at noSh ⊢
    rw [split, histM, List.filterMap_append, List.filterMap_cons, noSh]
  have run := (r.agree pskLimits n).running running
  have runM := (r.agree pskLimits m).running runningM
  have sameHello : (r.states n).hello = (r.states m).hello := by
    rw [run.hello, runM.hello, chEq]
  have helloEq : helloOf (r.states n) = helloOf (r.states m) := by simp only [helloOf, sameHello]
  have notRetry' : ¬ sh.IsRetry := fun h => notRetry (by
    rw [r.supported.retryRandom]; exact h)
  have retryEq : (r.states m).retry = Tls.historyRetry (hist (r.trace n)) := by
    rw [runM.retry_eq r.supported.retryRandom]
    unfold Tls.historyRetry
    rw [shEq, List.find?_append]
    have : ([sh].find? fun x => x.random == Tls.helloRetryRequestRandom) = none := by
      simp only [List.find?_cons, List.find?_nil]
      have : (sh.random == Tls.helloRetryRequestRandom) = false := by
        simpa [Tls.ServerHello.IsRetry] using notRetry'
      rw [this]
    rw [this, Option.or_none]
  -- the ClientHello the ServerHello answered
  have answer := (nextPhase_serverHello orderM).2.1
  obtain ⟨ch, helloM⟩ := Option.isSome_iff_exists.mp
    (runM.helloPhase (by rw [answer]; exact fun h => by cases h))
  have helloIs : helloOf (r.states m) = ch := by simp [helloOf, helloM]
  -- what the ServerHello's checks established of its PSK
  have pskOk := checkedM.fact (P := ∀ i, selectedIndex w sh = some i →
      ∃ p identity, selectedIdentity w (helloOf (r.states m)) i = some identity ∧
        pskByIdentity cfg identity.identity = some p ∧
        (k.suite sh.cipherSuite).map SuiteInfo.hash = some p.hash) (a := 47)
    (by simp [handshakeChecks, messageChecks, notRetry, ServerChecks])
  have eeOk := SentEncryptedExtensions.ok r.supported sameHello sel suiteIs
    (by rw [pskIs, helloEq]) pskOk (fun x hx => checked x (List.mem_append_right _ hx)) sent
    encodable
  have retryDecodes : ∀ hrr, (r.states m).retry = some hrr → ∀ e ∈ hrr.exts,
      interpreted e.etype = true → (w.extension .hrr e.etype e.data).isSome := by
    intro hrr h
    obtain ⟨_, _, _, facts⟩ := runM.retryOk hrr h
    exact facts.2.1.fact (a := 50) (by simp [extChecks])
  have generated : Generated k (r.states m) := fun p hp => (r.toRun.sharesGenerated m p hp).2
  have reply := SentServerHello.helloReplyWith r.supported server
    (by rw [helloIs]; exact runM.helloDecodes ch helloM) retryDecodes generated notRetry
    checkedM sentM encodableM _ _ ee eeOk
  rw [retryEq, helloIs] at reply
  refine ⟨m, sh, ch, lt, sendsM, by rw [onlyM]; exact List.mem_singleton_self _,
    runM.hello.symm.trans helloM, ?_, by rw [shEq]; simp, notRetry', fun env agrees => ?_, reply⟩
  · rw [chEq, ← runM.hello]
    exact helloM
  · have bound := runM.answerBound r.supported agrees (by rw [helloM]; rfl) (selectedIndex w sh)
    rw [helloIs] at bound
    obtain ⟨fns, psks, prior⟩ := bound
    refine ⟨fns, psks, ?_⟩
    have retryM : Tls.historyRetry (hist (r.trace m)) = Tls.historyRetry (hist (r.trace n)) :=
      (runM.retry_eq r.supported.retryRandom).symm.trans retryEq
    rw [← retryM, chEq]
    exact prior

#print axioms LabeledRun.encryptedExtensionsReplyOk

end TlsEngine
