import TlsBadBinderExample

/-! # A concrete handshake environment for the example servers

The run theorems for the server events quantify over every protocol
handshake environment that agrees with the engine (`EngineEnvironment`).
This file builds one: `engineEnvironment` applied to a concrete base
environment, `exampleBase`. So the `Tls.ServerPolicy.Bound` conclusions of
`LabeledRun.serverHelloBound` and `LabeledRun.encryptedExtensionsReplyOk`
are met by an actual environment on the example runs: `helloRun` (no PSK
configured) and `binderRun` (one external PSK, offered and selected).

The base's fields that `EngineEnvironment` does not fix are the example
crypto's: zero-filled hashes, signatures equal to `[1]`, every raw-key
chain acceptable, plaintext early-data protection. Certificate syntax is
the protocol's DER grammar (RFC 8446 sections 4.4.2.2 and 4.4.2.3, RFC 7250
section 3), and the recognized extensions are exactly the section 9.2
mandatory set.
-/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

/-- RFC 8446 section 9.2: every mandatory-to-implement extension is one
whose wire format the protocol spec states. -/
theorem mandatory_inScope (t : UInt16) (h : Tls.MandatoryExt t) : Tls.InScope t := by
  unfold Tls.MandatoryExt at h
  unfold Tls.InScope
  rcases h with h | h | h | h | h | h | h <;> subst h <;> simp

/-- RFC 8446 section 9.2: an endpoint that recognizes exactly the
mandatory-to-implement extensions. -/
def mandatoryRecognition : Tls.Recognition where
  recognized := Tls.MandatoryExt
  mandatory _ h := h
  withinScope := mandatory_inScope

/-- The example crypto's hash functions (zero-filled outputs of the
digest's length) as protocol hash functions. -/
def exampleHashFns (h : Tls.HashAlg) : Tls.HashFns :=
  ⟨crypto.hash h, crypto.hmac h, fun _ _ _ n => List.replicate n 0⟩

theorem exampleHashFns_valid (h : Tls.HashAlg) : (exampleHashFns h).Valid h :=
  ⟨fun _ => by simp [exampleHashFns, crypto], fun _ _ => by simp [exampleHashFns, crypto],
    fun _ _ _ _ _ => by simp [exampleHashFns]⟩

/-- Certificate facts for a peer that holds no local chains and decodes no
Key Usage or Extended Key Usage extension (RFC 8446 sections 4.2.5 and
4.4.2.2). Syntax is the protocol's DER grammar, and a key is compatible with
a scheme exactly when it is a key of the scheme's kind (section 4.2.3,
`Tls.SchemeKey`). -/
def exampleFacts : Tls.CertFacts where
  x509v3 := Tls.DerX509v3
  subjectPublicKeyInfo := Tls.DerSubjectPublicKeyInfo
  x509v3Syntax _ := Iff.rfl
  subjectPublicKeyInfoSyntax _ := Iff.rfl
  availableChains := []
  validChain _ := False
  sigScheme _ := none
  signerKeyParameters _ := none
  usesSha1 _ := False
  beginsPath _ := True
  keyCompatible cert scheme := ∃ key, Tls.EntryKey cert key ∧ Tls.SchemeKey scheme key
  keyCompatibleKey _ _ compatible := compatible
  signingAllowed _ _ := True
  oidRecognized _ := False
  matchesFilter _ _ := False
  keyUsage _ := none
  extendedKeyUsage _ := none
  keyUsageMatching _ _ _ := by simp
  extendedKeyUsageMatching _ _ _ := by simp

/-- The example crypto's signatures: a signature verifies when it is `[1]`. -/
def exampleSignatures : Tls.SignaturePrimitives where
  pkcs1 _ _ _ signature := signature = [1]
  pss _ _ _ _ _ _ signature := signature = [1]
  ecdsa _ _ _ _ signature := signature = [1]
  pureEd25519 _ _ signature := signature = [1]
  pureEd448 _ _ signature := signature = [1]
  other _ _ _ signature := signature = [1]

/-- A concrete base handshake environment. `engineEnvironment` replaces its
hash functions and PSK knowledge with the engine's. -/
def exampleBase : Tls.HandshakeEnvironment where
  recognition _ := mandatoryRecognition
  statelessServer := false
  hashFns := exampleHashFns
  hashFnsValid := exampleHashFns_valid
  keys := ⟨[], [], fun _ => []⟩
  facts := exampleFacts
  signaturePrimitives := exampleSignatures
  knownPskHash _ := none
  knownPskTicket _ := none
  clientPskHash _ := .sha256
  binderKey _ := []
  ownCertificates _ := []
  earlyParameters _ := none
  earlyEncrypt _ _ _ _ plaintext := plaintext
  earlyDecrypt _ _ _ _ ciphertext := some ciphertext
  earlyIv _ _ := []
  chainResult _ _ := .acceptable
  ocspSatisfactory _ _ := True
  transport := .stream
  quicCapable := false

/-- The handshake environment of the example server `helloRun`. -/
def helloEnvironment : Tls.HandshakeEnvironment :=
  engineEnvironment retryCodec crypto serverConfig serverSupported.records exampleBase

theorem helloEnvironment_agrees : EngineEnvironment retryCodec crypto serverConfig helloEnvironment :=
  engineEnvironment_agrees _ _ _ _ _

/-- The handshake environment of the example server `binderRun`, which is
configured with one external PSK. -/
def binderEnvironment : Tls.HandshakeEnvironment :=
  engineEnvironment badCodec crypto pskConfig badSupported.records exampleBase

theorem binderEnvironment_agrees : EngineEnvironment badCodec crypto pskConfig binderEnvironment :=
  engineEnvironment_agrees _ _ _ _ _

/-- The `Bound` conclusion of `LabeledRun.serverHelloBound` is non-vacuous
on `helloRun`: at step 2, the policy that answers with `serverReply` is
bound to the history and its last ClientHello in `helloEnvironment`. -/
theorem helloRun_serverHelloBound_env :
    ∃ r : LabeledRun retryCodec crypto serverConfig,
      r.toRun = helloRun ∧ SendsServerHello (r.inputs 2) serverReply ∧
      ∃ ch, (Tls.historyClientHellos (hist (r.trace 2))).getLast? = some ch ∧
        (answerPolicy retryCodec crypto serverConfig serverSupported.records (r.states 2)
          (selectedIndex retryCodec serverReply)).Bound helloEnvironment (hist (r.trace 2)) ch := by
  obtain ⟨r, hr, input, ch, last, bound⟩ := helloRun_serverHelloBound
  exact ⟨r, hr, input, ch, last, bound _ helloEnvironment_agrees⟩

#print axioms helloRun_serverHelloBound_env

/-- The `Bound` conjunct of `LabeledRun.encryptedExtensionsReplyOk` is
non-vacuous on `helloRun`: the EncryptedExtensions step 3 sends is paired
with the ServerHello of an earlier step `m`, whose policy is bound to the
history before the EncryptedExtensions in `helloEnvironment`. -/
theorem helloRun_encryptedExtensionsBound_env :
    ∃ r : LabeledRun retryCodec crypto serverConfig,
      r.toRun = helloRun ∧ r.inputs 3 = .send (.encryptedExtensions serverExtensions) ∧
      ∃ m sh ch, m < 3 ∧ SendsServerHello (r.inputs m) sh ∧
        (Tls.historyClientHellos (hist (r.trace 3))).getLast? = some ch ∧
        (answerPolicy retryCodec crypto serverConfig serverSupported.records (r.states m)
          (selectedIndex retryCodec sh)).Bound helloEnvironment (hist (r.trace 3)) ch ∧
        Tls.ServerReplyOk (answerPolicy retryCodec crypto serverConfig serverSupported.records
          (r.states m) (selectedIndex retryCodec sh))
          (Tls.historyRetry (hist (r.trace 3))) ch (.hello sh serverExtensions) := by
  obtain ⟨r, hr, input, m, sh, ch, lt, sends, _, _, last, _, _, bound, reply⟩ :=
    helloRun_encryptedExtensionsReplyOk
  exact ⟨r, hr, input, m, sh, ch, lt, sends, last, bound _ helloEnvironment_agrees, reply⟩

#print axioms helloRun_encryptedExtensionsBound_env

/-- `LabeledRun.serverHelloBound` with an offered, configured PSK: at step 1
of `binderRun` the server is asked to send `pskReply`, which selects the
external PSK at index 0. The policy at that step, selecting it, is bound to
the history in `binderEnvironment`; in particular the environment's hash,
binder key and (absent) stored ticket for identity `[1]` are the policy's. -/
theorem binderRun_serverHelloBound_env :
    ∃ r : LabeledRun badCodec crypto pskConfig,
      r.toRun = binderRun ∧ SendsServerHello (r.inputs 1) pskReply ∧
      ∃ ch, (Tls.historyClientHellos (hist (r.trace 1))).getLast? = some ch ∧
        (answerPolicy badCodec crypto pskConfig badSupported.records (r.states 1)
          (selectedIndex badCodec pskReply)).Bound binderEnvironment (hist (r.trace 1)) ch := by
  obtain ⟨r, hr⟩ := binderRun.labeled
  have limits : PskLimits pskConfig := fun p m => by
    simp only [pskConfig, List.mem_singleton] at m
    subst m
    simp [externalPsk]
  have input : SendsServerHello (r.inputs 1) pskReply :=
    Or.inl (congrArg (fun x => x.inputs 1) hr)
  obtain ⟨ch, last, bound⟩ := r.serverHelloBound limits input (selectedIndex badCodec pskReply)
  exact ⟨r, hr, input, ch, last, bound _ binderEnvironment_agrees⟩

#print axioms binderRun_serverHelloBound_env

/-- The environment knows the PSK `binderRun` offers: identity `[1]` has a
hash in `binderEnvironment`, so the PSK clause of `Bound` on that run is
about a real entry, not an empty table. -/
theorem binderEnvironment_knows : (binderEnvironment.knownPskHash [1]).isSome := by
  simp +decide

end

end HandshakeExample

end TlsEngine
