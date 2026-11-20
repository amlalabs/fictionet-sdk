import TlsSenderPolicy

/-! # The server policy of an engine server

Spec done check 2. The protocol's server policy (`Tls.ServerPolicy`) that an
engine server stands for when it answers the ClientHello it holds in state
`c`: `answerPolicy`. It is read off the configuration, the crypto services
and the state, as `senderPolicy` is for the client. The one choice it takes
from outside is `sel`, the offered PSK index the server's reply selects
(none for a HelloRetryRequest, which accepts no PSK, section 4.2.11).
-/

namespace TlsEngine

/-- RFC 8446 section 4.2.11: the configured PSK named by the identity at
index `i` of a ClientHello's pre_shared_key. -/
def knownPsk (w : Codec) (cfg : Config) (ch : ClientHello) (i : Nat) : Option Psk :=
  (selectedIdentity w ch i).bind fun identity => pskByIdentity cfg identity.identity

/-- RFC 8446 section 7.1: the binder_key of a PSK. -/
def binderKeyOf (w : Codec) (k : Crypto) (p : Psk) : Bytes :=
  derive w k p.hash (extract k p.hash (zeros p.hash) p.secret)
    (if p.external then "ext binder" else "res binder") []

/-- RFC 8446 section 4.2.10: the server's age check of the resumption PSK
at index `i` at time `now`: the index, the deobfuscated age, and whether it
is within the configured tolerance of the time since issue. -/
def ageCheck (w : Codec) (cfg : Config) (now : Nat) (ch : ClientHello) (i : Nat) :
    Option (Nat × Nat × Bool) :=
  (selectedIdentity w ch i).bind fun identity => (pskByIdentity cfg identity.identity).bind fun p =>
    if p.external then none else
      let age := (identity.obfuscatedTicketAge.toNat + 2 ^ 32 - p.ageAdd.toNat) % 2 ^ 32
      let elapsed := now - p.issuedAt
      some (i, age, decide (age ≤ elapsed + cfg.ticketAgeTolerance ∧
        elapsed ≤ age + cfg.ticketAgeTolerance))

/-- RFC 8446 sections 4.1.1, 4.2.10, 4.2.11, 4.2.11.2 and 9.1, RFC 6066
section 3, RFC 7301 section 3.2: the protocol's server policy for an engine
server with configuration `cfg` answering the ClientHello it holds in state
`c` (`helloOf c`), selecting the offered PSK `sel`.
- Suites, groups, CertificateVerify schemes and ALPN protocols are the
  configured ones.
- The server knows the configured PSKs the offer names (`pskByIdentity`,
  as the engine's checks read them); their binder keys come from the key
  schedule (section 7.1), and the hash functions are the crypto services.
- The binder transcript's prior messages are the state's first ClientHello
  and HelloRetryRequest, as `binderTranscript` uses them.
- The selected PSK is `sel` when the server knows it.
- The engine picks its credential without the server name (`UsableCredential`
  and `ChainFits` read no server_name), so it does not use the name; it
  recognizes the configured name, or every name when none is configured
  (`LocalAbortAllowed` aborts with unrecognized_name only then).
- Early data uses the PSK at index 0, with its origin as the client side
  reads it (`originAt`); the age checks are the server's check of the
  selected resumption PSK (`ageCheck`).
- The 0-RTT record is the instance's (`Config.replay`, section 8). -/
def answerPolicy (w : Codec) (k : Crypto) (cfg : Config) (services : RecordServicesOk w k)
    (c : State) (sel : Option Nat) : Tls.ServerPolicy where
  impl := engineImpl cfg
  suites := cfg.suites
  groups := cfg.groups
  sigSchemes := cfg.signatureAlgorithms
  suitesSupported := fun _ h => List.mem_cons_of_mem _ h
  groupsSupported := fun _ h => List.mem_cons_of_mem _ h
  sigSchemesSupported := fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  alpn := cfg.alpn
  pskHash i := (knownPsk w cfg (helloOf c) i).map Psk.hash
  binderKey i := ((knownPsk w cfg (helloOf c) i).map (binderKeyOf w k)).getD []
  fns h := ⟨k.hash h, k.hmac h, fun s l c n => expandLabel w k h s l c n⟩
  fnsValid h := ⟨services.hashLength h, services.hmacLength h,
    fun _ _ _ _ _ => services.expandLength _ _ _ _⟩
  prior := match c.firstHello, c.retry with
    | some first, some retry => some (Tls.clientHelloMsg first, Tls.serverHelloMsg retry)
    | _, _ => none
  selectedPsk := sel.filter fun i => (knownPsk w cfg (helloOf c) i).isSome
  selectedKnown i h := by
    cases sel with
    | none => cases h
    | some j =>
      simp only [Option.filter] at h
      split at h
      · rename_i known
        cases h
        simpa [Option.isSome_iff_ne_none] using known
      · cases h
  usesSni _ := false
  usesSniSent _ h := by cases h
  earlyDataParamsMatch suite alpn := ∃ (p : Tls.PskOrigin) (limit : Option UInt32),
    (knownPsk w cfg (helloOf c) 0).map (originAt c.nowMs) = some p ∧ p.EarlyParameters suite alpn limit
  earlyDataOrigin := (knownPsk w cfg (helloOf c) 0).map (originAt c.nowMs)
  earlyDataParameters _ _ := Iff.rfl
  answeredAt := c.nowMs
  pskTicket i := match (knownPsk w cfg (helloOf c) i).map (originAt c.nowMs) with
    | some (.ticket t age _ _ _) => some (t, age)
    | _ => none
  ticketAgeToleranceMs := cfg.ticketAgeTolerance
  ticketAgeChecks := ((sel.filter fun i => (knownPsk w cfg (helloOf c) i).isSome).bind
    (ageCheck w cfg c.nowMs (helloOf c))).toList
  earlyTicketSource t age suite alpn cert h := ⟨age, by simp only [h]⟩
  recognizesName n := cfg.serverName = [] ∨ n = cfg.serverName
  transport := cfg.transport
  zeroRttAccepted := cfg.replay.accepted
  apparentReplay ch := cfg.replay.apparent ch = true
  replayRecorded := cfg.replay.recorded
  replayKeyValidated ch ch' same := by rw [cfg.replay.keyValidated ch ch' same]

/-- RFC 8446 section 4.2.11.2: the engine's binder for a PSK is the value
the protocol fixes under the engine's server policy, before or after a
retry (the policy's prior messages are the state's first ClientHello and
HelloRetryRequest, as `binderTranscript` uses them). -/
theorem answerPolicy_binder {w : Codec} {k : Crypto} {cfg : Config} {services : RecordServicesOk w k}
    {c : State} {sel : Option Nat} {o : Tls.OfferedPsks} (p : Psk)
    (eo : ExtIs w (helloOf c).exts 41 (.offeredPsks o)) :
    binder w k c (helloOf c) p = Tls.expectedBinder p.hash
      ((answerPolicy w k cfg services c sel).fns p.hash) (binderKeyOf w k p)
      (answerPolicy w k cfg services c sel).prior (helloOf c) o.binders := by
  simp only [binder, binderTranscript, answerPolicy, binderKeyOf, truncateHello_of eo]
  cases c.firstHello <;> cases c.retry <;> rfl

/-- The PSK the engine reads at an offered index is the one the policy knows. -/
theorem knownPsk_of {w : Codec} {cfg : Config} {ch : ClientHello} {o : Tls.OfferedPsks}
    (eo : ExtIs w ch.exts 41 (.offeredPsks o)) {i : Nat} {identity : PskIdentity}
    (hid : o.identities[i]? = some identity) :
    knownPsk w cfg ch i = pskByIdentity cfg identity.identity := by
  obtain ⟨d, found, dec⟩ := eo
  simp only [knownPsk, selectedIdentity, found, Option.bind_some]
  rw [show w.extension .ch 41 d = some (.offeredPsks o) from dec]
  simp [hid]

/-- RFC 8446 sections 4.2.10 and 8.3: the engine server's stored tickets, by
identity: the ticket of each configured resumption PSK and the time it was
issued at. External PSKs have none. -/
def ticketStore (cfg : Config) (identity : Bytes) : Option (NewSessionTicket × Nat) :=
  (pskByIdentity cfg identity).bind fun p =>
    match originAt 0 p with
    | .ticket t _ _ _ _ => some (t, p.issuedAt)
    | .external .. => none

/-- RFC 8446 sections 4.1.2, 4.2.10, 4.2.11.1 and 8.3: the ticket clause of
`Tls.ServerPolicy.Bound` for the engine's server policy in any state. The
policy's ticket at each offered index is the stored one, aged from its
issue time to the state's clock (`answeredAt`). It holds for a first and a
second ClientHello alike, each at the time the server answers it. -/
theorem answerPolicy_pskTicket {w : Codec} {k : Crypto} {cfg : Config}
    {services : RecordServicesOk w k} {c : State} {sel : Option Nat} {o : Tls.OfferedPsks}
    (eo : ExtIs w (helloOf c).exts 41 (.offeredPsks o)) {i : Nat} {identity : PskIdentity}
    (hid : o.identities[i]? = some identity) :
    (answerPolicy w k cfg services c sel).pskTicket i =
      (ticketStore cfg identity.identity).map
        (fun stored => (stored.1, (answerPolicy w k cfg services c sel).answeredAt - stored.2)) := by
  simp only [answerPolicy, knownPsk_of eo hid, ticketStore]
  cases pskByIdentity cfg identity.identity with
  | none => rfl
  | some p =>
    simp only [Option.map_some, Option.bind_some, originAt]
    cases p.external <;> rfl

end TlsEngine
