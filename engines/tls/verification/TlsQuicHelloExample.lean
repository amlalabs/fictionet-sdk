import TlsRetryExample
import TlsClientHello
import TlsServerHello

/-! # quic_transport_parameters in a ClientHello and an EncryptedExtensions

RFC 9001 section 8.2: over QUIC the ClientHello and EncryptedExtensions
carry quic_transport_parameters (57); over a byte stream they do not, and an
implementation that supports the extension refuses it there with
unsupported_extension. One ClientHello (`quicHello`) and one
EncryptedExtensions (`quicEE`) meet both the engine's sender rules and the
protocol's `Tls.ClientHelloOk` and `Tls.EncryptedExtensionsOk` for a QUIC
configuration, and fail them for a stream one.
-/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

/-- RFC 9000 section 18.2: one transport parameter, initial_max_data (4)
of length 4 holding the variable-length integer 65536. TLS does not read
it. -/
def quicParams : Bytes := [0x04, 0x04, 0x80, 0x01, 0x00, 0x00]

/-- The example ClientHello with quic_transport_parameters added:
supported_versions [TLS 1.3], signature_algorithms, supported_groups,
key_share, server_certificate_type, and 57. Its legacy_session_id is empty
(RFC 9001 section 8.4). -/
def quicHello : ClientHello :=
  ⟨0x0303, List.replicate 32 0, [], [0x1301], [0], some (clientHello.exts ++ [⟨57, quicParams⟩])⟩

/-- The example client configuration, over QUIC. -/
def quicConfig : Config := { config with transport := .quic, quicCapable := true }

/-- The example server configuration, over QUIC. -/
def quicServerConfig : Config := { serverConfig with transport := .quic, quicCapable := true }

/-- The example server configuration over a byte stream, implementing
quic_transport_parameters. -/
def capableServerConfig : Config := { serverConfig with quicCapable := true }

theorem quicSupported : Supported retryCodec crypto quicConfig := retrySupported

theorem quicServerSupported : Supported retryCodec crypto quicServerConfig := serverSupported

@[local simp] theorem encode_eq' (w : Codec) (m : Body) : w.encode m = encode m := rfl

attribute [local simp] config start shared helloOf crypto info clientHello Tls.ClientHello.exts
  Side.peer retryCodec retryExtension extension findExt Has ExtIs sigs certSigs offered grouped modes
  Tls.HashAlg.length Tls.suiteHash placeVersions placeGroups placeSchemes placeShares
  placeCertificateTypes placeVersion placeShare placeCertificateType
attribute [local simp] goodNil goodCons handshakeChecks messageChecks quicChecks Tls.QuicExt
  helloChecks extChecks extTypes placements interpreted Responses nextPhase SenderChecks SentHello
  legacySignature unallocatedSignature sha1 Tls.ExtType.quicTransportParameters
  quicConfig quicServerConfig capableServerConfig serverConfig quicHello quicParams

theorem quicHello_bodies :
    ∀ e ∈ quicHello.exts, Tls.QuicExt .quic .ch e.etype ∨ Tls.ExtBodyValid .ch e.etype e.data := by
  intro e he
  simp only [quicHello, Tls.ClientHello.exts, Option.getD_some, List.mem_append,
    List.mem_singleton] at he
  rcases he with he | rfl
  · exact Or.inr (clientHello_bodies e he)
  · exact Or.inl ⟨rfl, rfl, Or.inl rfl⟩

/-- The engine's checks and sender rules hold for `quicHello`, sent by the
QUIC client as its first ClientHello. -/
theorem quicSendChecks :
    Good (handshakeChecks retryCodec crypto quicConfig shared .client (.clientHello quicHello)) ∧
    SenderChecks retryCodec crypto quicConfig shared.nowMs shared .client
      (.clientHello quicHello) := by
  dsimp
  simp [publicValid]
  have body := clientHello_bodies
  simp only [clientHello, Tls.ClientHello.exts, Option.getD_some, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at body
  exact ⟨schemeOrder, body⟩

set_option maxRecDepth 8000 in
theorem quicEncodable : retryCodec.encodable (.clientHello quicHello) := by
  dsimp only [Codec.encodable, Tls.Body.syn, Tls.clientHelloG, Tls.extsG,
    Tls.listVec, Tls.extensionG, Tls.Bound.Holds]
  simp +decide [publicValue, quicHello, quicParams]

/-- RFC 9001 section 8.2: `quicHello` meets `Tls.ClientHelloOk` for the QUIC
client's policy (`senderPolicy`, transport QUIC). -/
theorem quicHelloOk :
    Tls.ClientHelloOk (senderPolicy retryCodec crypto quicConfig quicSupported.records shared.nowMs
      (some quicHello)) quicHello := by
  apply SentHello.clientHelloOk quicSupported
  · intro p hp
    simp only [shared, start, List.mem_singleton] at hp
    subst hp
    exact ⟨by simp, List.replicate 64 0, rfl⟩
  · rfl
  · rfl
  · exact quicSendChecks.1
  · exact quicSendChecks.2
  · exact quicEncodable

#print axioms quicHelloOk

/-- Over a byte stream the same hello is wrong: RFC 9001 section 8.2,
endpoints "MUST NOT send this extension in a TLS connection that does not
use QUIC". -/
theorem quicHello_not_stream :
    ¬ Tls.ClientHelloOk (senderPolicy retryCodec crypto config retrySupported.records shared.nowMs
      (some quicHello)) quicHello := by
  intro ok
  obtain ⟨_, _, _, _, _, _, _, _, _, iff, _⟩ := ok
  have : (senderPolicy retryCodec crypto config retrySupported.records shared.nowMs
      (some quicHello)).transport = .quic :=
    iff.mpr ⟨⟨57, quicParams⟩, by simp, rfl⟩
  exact absurd this (by simp [senderPolicy])

/-- Over QUIC, the hello without quic_transport_parameters is wrong. -/
theorem plainHello_not_quic :
    ¬ Tls.ClientHelloOk (senderPolicy retryCodec crypto quicConfig quicSupported.records shared.nowMs
      (some clientHello)) clientHello := by
  intro ok
  obtain ⟨_, _, _, _, _, _, _, _, _, iff, _⟩ := ok
  obtain ⟨e, he, et⟩ := iff.mp (by simp [senderPolicy])
  simp only [clientHello, Tls.ClientHello.exts, Option.getD_some, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [Tls.ExtType.quicTransportParameters] at et

#print axioms quicHello_not_stream
#print axioms plainHello_not_quic

/-- A byte-stream server that implements quic_transport_parameters refuses
`quicHello`: its check fails, with unsupported_extension (110). -/
theorem capableServer_refuses :
    ((capableServerConfig.transport = .stream → capableServerConfig.quicCapable = true →
        ¬ Has quicHello.exts 57), (110 : UInt8)) ∈
      handshakeChecks retryCodec crypto capableServerConfig serverStart .client
        (.clientHello quicHello) ∧
    ¬ (capableServerConfig.transport = .stream → capableServerConfig.quicCapable = true →
        ¬ Has quicHello.exts 57) := by
  refine ⟨?_, ?_⟩
  · simp only [handshakeChecks, messageChecks, quicChecks, List.mem_append, List.mem_cons,
      true_or, or_true]
  · simp

#print axioms capableServer_refuses

/-! ## The EncryptedExtensions -/

/-- RFC 9000 section 18.2: the server's transport parameters, here
initial_max_data again. -/
def serverParams : Bytes := [0x04, 0x04, 0x80, 0x01, 0x00, 0x00]

/-- RFC 9001 section 8.2: an EncryptedExtensions carrying
quic_transport_parameters, after the server's supported_groups (the engine
sends its group preferences when its first group got no share, RFC 8446
section 4.2.7). -/
def quicEE : List Extension := [⟨10, [0, 4, 0, 23, 0, 29]⟩, ⟨57, serverParams⟩]

theorem groupsBody : Tls.ExtBodyValid .ee 10 [0, 4, 0, 23, 0, 29] := by
  unfold Tls.ExtBodyValid
  repeat (first | exact Or.inl ⟨rfl, Or.inr rfl, [23, 29], serverGroupsParses⟩ | apply Or.inr)

/-- The QUIC server holding `quicHello`. -/
def quicAnswering : State :=
  { phase := .encryptedExtensions, firstHello := some quicHello, hello := some quicHello }

/-- The engine's sender rules hold for `quicEE` at the QUIC server. -/
theorem quicEE_sent :
    SenderChecks retryCodec crypto quicServerConfig quicAnswering.nowMs quicAnswering .server
      (.encryptedExtensions quicEE) := by
  simp [quicEE, serverParams, quicAnswering, helloOf]
  exact groupsBody

/-- RFC 9001 section 8.2: `quicEE` meets `Tls.EncryptedExtensionsOk` for
`quicHello` under the QUIC server's policy. -/
theorem quicEE_ok (kc : Tls.KeyChoice) :
    Tls.EncryptedExtensionsOk (answerPolicy retryCodec crypto quicServerConfig
      quicServerSupported.records quicAnswering none) quicHello 0x1301 kc none false quicEE := by
  have transport : (answerPolicy retryCodec crypto quicServerConfig quicServerSupported.records
      quicAnswering none).transport = .quic := rfl
  refine ⟨?_, by simp [Tls.NoDupExts, quicEE], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp +decide [quicEE, serverParams, Tls.encryptedExtensionsG, Tls.extsG, Tls.listVec,
      Tls.Bound.Holds, Tls.vec, Tls.extensionG]
  · intro ext _ h hx
    obtain ⟨_, found, _⟩ := hx
    rcases h with rfl | rfl <;> simp +decide [quicEE, Tls.findExt,
      Tls.ExtType.clientCertificateType, Tls.ExtType.serverCertificateType] at found
  · intro h
    simp [answerPolicy, helloOf, quicAnswering] at h
  · intro e he
    simp only [quicEE, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨by simp [Tls.extTypes], Or.inr ⟨?_, ?_, groupsBody⟩⟩
      · simp [Tls.InScope, Tls.ExtType.supportedGroups]
      · exact ⟨(Tls.ExtType.supportedGroups, [.ch, .ee]), by simp [Tls.extTable], rfl, by simp⟩
    · exact ⟨by simp [Tls.extTypes], Or.inl ⟨transport, rfl, Or.inr rfl⟩⟩
  · rw [transport]
    exact ⟨fun _ => ⟨⟨57, serverParams⟩, by simp [quicEE], rfl⟩, fun _ => rfl⟩
  · rintro ⟨_, h, e⟩
    simp only [quicEE, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [Tls.ExtType.alpn] at e
  · constructor
    · intro h
      cases h
    · rintro ⟨_, h, e⟩
      simp only [quicEE, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp [Tls.ExtType.earlyData] at e
  · intro h
    cases h

#print axioms quicEE_sent
#print axioms quicEE_ok

/-- Over a byte stream the same EncryptedExtensions is wrong. -/
theorem quicEE_not_stream (kc : Tls.KeyChoice) :
    ¬ Tls.EncryptedExtensionsOk (answerPolicy retryCodec crypto serverConfig serverSupported.records
      quicAnswering none) quicHello 0x1301 kc none false quicEE := by
  intro ok
  obtain ⟨_, _, _, _, _, iff, _⟩ := ok
  have : (answerPolicy retryCodec crypto serverConfig serverSupported.records quicAnswering
      none).transport = .quic := iff.mpr ⟨⟨57, serverParams⟩, by simp [quicEE], rfl⟩
  exact absurd this (by simp [answerPolicy])

/-- Over QUIC, an empty EncryptedExtensions is wrong. -/
theorem emptyEE_not_quic (kc : Tls.KeyChoice) :
    ¬ Tls.EncryptedExtensionsOk (answerPolicy retryCodec crypto quicServerConfig
      quicServerSupported.records quicAnswering none) quicHello 0x1301 kc none false [] := by
  intro ok
  obtain ⟨_, _, _, _, _, iff, _⟩ := ok
  obtain ⟨_, h, _⟩ := iff.mp rfl
  cases h

#print axioms quicEE_not_stream
#print axioms emptyEE_not_quic

end

end HandshakeExample

end TlsEngine
