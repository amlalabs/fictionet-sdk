import TlsQuicServiceExample

namespace TlsEngine.QuicExample.H3

open HandshakeExample

noncomputable section

/-- The ALPN wire encoding of the HTTP/3 protocol name. -/
def h3Alpn : Bytes := [0, 3, 2, 0x68, 0x33]

/-- Extend the example decoder with the HTTP/3 ALPN offer and selection. -/
def h3Extension (place : Place) (kind : UInt16) (bytes : Bytes) : Option ExtValue :=
  match place, kind with
  | .ch, 16 | .ee, 16 =>
      if bytes = h3Alpn then some (.protocols [[0x68, 0x33]])
      else none
  | _, _ => retryExtension place kind bytes

def h3Codec : Codec := { retryCodec with extension := h3Extension }

theorem h3Extension_cases {p : Place} {t : UInt16} {b : Bytes} {v : ExtValue}
    (decoded : h3Extension p t b = some v) :
    ((p = .ch ∨ p = .ee) ∧ t = 16 ∧ b = h3Alpn ∧ v = .protocols [[0x68, 0x33]]) ∨
      retryExtension p t b = some v := by
  unfold h3Extension at decoded
  split at decoded
  · split at decoded
    · cases decoded
      exact Or.inl ⟨Or.inl rfl, rfl, by assumption, rfl⟩
    · cases decoded
  · split at decoded
    · cases decoded
      exact Or.inl ⟨Or.inr rfl, rfl, by assumption, rfl⟩
    · cases decoded
  · exact Or.inr decoded

theorem h3Extension_retry {p : Place} {t : UInt16} {b : Bytes} {v : ExtValue}
    (decoded : retryExtension p t b = some v) : h3Extension p t b = some v := by
  unfold h3Extension
  split
  · simp [retryExtension, extension] at decoded
  · simp [retryExtension, extension] at decoded
  · exact decoded

theorem h3Alpn_parses : Tls.protocolNameListG.Parses h3Alpn [[0x68, 0x33]] := by
  simp +decide [Tls.protocolNameListG, Tls.listVec, Tls.opaqueVec,
    Tls.Grammar.Parses, Tls.Bound.Holds, Tls.vec, Tls.be, Tls.lenWidth]

theorem h3Codec_extensions : CodecExtensions h3Codec := by
  constructor
  · intro p t b v inter decoded
    rcases h3Extension_cases decoded with ⟨place, rfl, rfl, rfl⟩ | old
    · exact ⟨rfl, place, h3Alpn_parses⟩
    · exact retryCodec_extensions.sound p t b v inter old
  · intro p t b v inter decoded
    rcases h3Extension_cases decoded with ⟨_, rfl, rfl, rfl⟩ | old
    · rfl
    · exact h3Extension_retry (retryCodec_extensions.context p t b v inter old)

/-- The client sends its source connection ID and offers HTTP/3. -/
def h3Hello : ClientHello :=
  ⟨0x0303, List.replicate 32 0, [], [0x1301], [0],
    some (clientHello.exts ++ [⟨16, h3Alpn⟩, ⟨57, quicParams ++ [0x0f, 0x01, 0x01]⟩])⟩

/-- The server identifies the original destination and its source connection ID. -/
def h3EE : List Extension :=
  [⟨10, [0, 4, 0, 23, 0, 29]⟩, ⟨16, h3Alpn⟩,
    ⟨57, serverParams ++ [0x00, 0x08] ++ List.replicate 8 7 ++
      [0x0f, 0x08] ++ List.replicate 8 9⟩]

def h3ClientConfig : Config := { certQuicConfig with alpn := [[0x68, 0x33]] }

def h3ServerConfig : Config := { quicServerConfig with alpn := [[0x68, 0x33]] }

theorem h3Records : RecordServicesOk h3Codec certCrypto :=
  ⟨certRecords.recordBytes, certRecords.header, certRecords.expandLength,
    certRecords.hashLength, certRecords.hmacLength, certRecords.nonceParameters,
    certRecords.suiteHash⟩

theorem h3_not_grease : ¬ Tls.IsGreaseAlpn [0x68, 0x33] := by
  simp [Tls.IsGreaseAlpn, Tls.Grease.values, Tls.u16, Tls.be]
  decide +kernel

theorem h3Supported : Supported h3Codec certCrypto h3ClientConfig := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
    ⟨c1, c2, c3, _, _, c6⟩, a16, a17, a18, a19, a20, _, _, grease, credentials, fresh⟩ :=
    retrySupported
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
    ⟨c1, c2, c3, x509Service_ok _ _, ?_, c6⟩, a16, a17, a18, a19, a20,
    h3Records, h3Codec_extensions, ⟨grease.1, grease.2.1, ?_⟩, credentials, fresh⟩
  · intro alg key tbs signature accepted
    have oid : alg.algorithm = [1, 3, 101, 112] := accepted.1
    rw [oid]
    decide
  · intro protocol mem
    simp only [h3ClientConfig, List.mem_singleton] at mem
    subst mem
    exact h3_not_grease

theorem h3ServerRecords : RecordServicesOk h3Codec crypto :=
  let r := retrySupported.records
  ⟨r.recordBytes, r.header, r.expandLength, r.hashLength, r.hmacLength, r.nonceParameters,
    r.suiteHash⟩

theorem h3ServerSupported : Supported h3Codec crypto h3ServerConfig := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
    a16, a17, a18, a19, a20, _, _, grease, credentials, fresh⟩ := quicServerSupported
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
    a16, a17, a18, a19, a20, h3ServerRecords, h3Codec_extensions,
    ⟨grease.1, grease.2.1, ?_⟩, credentials, fresh⟩
  intro protocol mem
  simp only [h3ServerConfig, List.mem_singleton] at mem
  subst mem
  exact h3_not_grease

@[local simp] theorem encode_eq (w : Codec) (m : Body) : w.encode m = encode m := rfl

attribute [local simp] config start shared helloOf crypto certCrypto info clientHello
  Tls.ClientHello.exts Side.peer h3Codec h3Extension h3Alpn retryCodec retryExtension extension
  findExt Has ExtIs sigs certSigs offered grouped modes Tls.HashAlg.length Tls.suiteHash
  placeVersions placeGroups placeSchemes placeShares placeCertificateTypes placeVersion
  placeShare placeCertificateType goodNil goodCons handshakeChecks messageChecks quicChecks
  Tls.QuicExt helloChecks extChecks extTypes placements interpreted Responses nextPhase
  SenderChecks SentHello legacySignature unallocatedSignature sha1 Tls.ExtType.quicTransportParameters
  h3ClientConfig h3ServerConfig certQuicConfig quicConfig quicServerConfig serverConfig
  h3Hello h3EE quicParams serverParams

theorem h3Alpn_body (place : Tls.MsgKind) (scope : place = .ch ∨ place = .ee) :
    Tls.ExtBodyValid place 16 h3Alpn := by
  unfold Tls.ExtBodyValid
  repeat (first | exact Or.inl ⟨rfl, scope, [[0x68, 0x33]], h3Alpn_parses⟩ | apply Or.inr)

theorem h3Hello_bodies : ∀ e ∈ h3Hello.exts,
    Tls.QuicExt .quic .ch e.etype ∨ Tls.ExtBodyValid .ch e.etype e.data := by
  intro e mem
  simp only [h3Hello, Tls.ClientHello.exts, Option.getD_some, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with old | rfl | rfl
  · exact Or.inr (clientHello_bodies e old)
  · exact Or.inr (h3Alpn_body .ch (Or.inl rfl))
  · exact Or.inl ⟨rfl, rfl, Or.inl rfl⟩

theorem h3SendChecks :
    Good (handshakeChecks h3Codec certCrypto h3ClientConfig shared .client (.clientHello h3Hello)) ∧
    SenderChecks h3Codec certCrypto h3ClientConfig shared.nowMs shared .client
      (.clientHello h3Hello) := by
  have checked :
      Good (handshakeChecks h3Codec crypto quicConfig shared .client (.clientHello h3Hello)) ∧
      SenderChecks h3Codec crypto quicConfig shared.nowMs shared .client
        (.clientHello h3Hello) := by
    dsimp
    simp [publicValid]
    have body := h3Hello_bodies
    simp at body
    exact ⟨schemeOrder, body⟩
  exact checked

set_option maxRecDepth 8000 in
theorem h3Encodable : h3Codec.encodable (.clientHello h3Hello) := by
  dsimp only [Codec.encodable, Tls.Body.syn, Tls.clientHelloG, Tls.extsG,
    Tls.listVec, Tls.extensionG, Tls.Bound.Holds]
  simp +decide [publicValue]

theorem h3HelloOk :
    Tls.ClientHelloOk (senderPolicy h3Codec certCrypto h3ClientConfig h3Supported.records
      shared.nowMs (some h3Hello)) h3Hello := by
  apply SentHello.clientHelloOk h3Supported
  · intro p mem
    simp only [shared, start, List.mem_singleton] at mem
    subst mem
    exact ⟨by simp, List.replicate 64 0, rfl⟩
  · rfl
  · rfl
  · exact h3SendChecks.1
  · exact h3SendChecks.2
  · exact h3Encodable

def h3Answering : State :=
  { phase := .encryptedExtensions, firstHello := some h3Hello, hello := some h3Hello }

theorem h3EE_sent :
    SenderChecks h3Codec crypto h3ServerConfig h3Answering.nowMs h3Answering .server
      (.encryptedExtensions h3EE) := by
  simp [h3Answering, helloOf]
  refine ⟨groupsBody, h3Alpn_body .ee (Or.inr rfl), ?_⟩
  intro ns decoded protocol mem
  change some (ExtValue.protocols [[0x68, 0x33]]) = some (.protocols ns) at decoded
  have protocols : ns = [[0x68, 0x33]] :=
    (ExtValue.protocols.inj (Option.some.inj decoded)).symm
  simpa [protocols] using mem

theorem h3EE_ok (kc : Tls.KeyChoice) :
    Tls.EncryptedExtensionsOk (answerPolicy h3Codec crypto h3ServerConfig
      h3ServerSupported.records h3Answering none) h3Hello 0x1301 kc
      (some [0x68, 0x33]) false h3EE := by
  have transport : (answerPolicy h3Codec crypto h3ServerConfig h3ServerSupported.records
      h3Answering none).transport = .quic := rfl
  refine ⟨?_, by simp [Tls.NoDupExts], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp +decide [Tls.encryptedExtensionsG, Tls.extsG, Tls.listVec, Tls.Bound.Holds,
      Tls.vec, Tls.extensionG]
  · intro ext _ types hx
    obtain ⟨_, found, _⟩ := hx
    rcases types with rfl | rfl <;>
      simp +decide [Tls.findExt, Tls.ExtType.clientCertificateType,
        Tls.ExtType.serverCertificateType] at found
  · intro uses
    simp [answerPolicy] at uses
  · intro e mem
    simp only [h3EE, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · refine ⟨by simp [Tls.extTypes], Or.inr ⟨?_, ?_, groupsBody⟩⟩
      · simp [Tls.InScope, Tls.ExtType.supportedGroups]
      · exact ⟨(Tls.ExtType.supportedGroups, [.ch, .ee]), by simp [Tls.extTable], rfl, by simp⟩
    · refine ⟨by simp [Tls.extTypes], Or.inr ⟨?_, ?_, h3Alpn_body .ee (Or.inr rfl)⟩⟩
      · simp [Tls.InScope, Tls.ExtType.alpn]
      · exact ⟨(Tls.ExtType.alpn, [.ch, .ee]), by simp [Tls.extTable], rfl, by simp⟩
    · exact ⟨by simp [Tls.extTypes], Or.inl ⟨transport, rfl, Or.inr rfl⟩⟩
  · rw [transport]
    exact ⟨fun _ => ⟨⟨57, serverParams ++ [0x00, 0x08] ++ List.replicate 8 7 ++
      [0x0f, 0x08] ++ List.replicate 8 9⟩, by simp, rfl⟩, fun _ => rfl⟩
  · refine ⟨⟨h3Alpn, ?_, h3Alpn_parses⟩,
      ⟨[[0x68, 0x33]], ⟨h3Alpn, ?_, h3Alpn_parses⟩, by simp⟩,
      by simp [answerPolicy], h3_not_grease⟩ <;>
      simp [Tls.findExt, Tls.ExtType.alpn]
  · constructor
    · intro h
      cases h
    · rintro ⟨_, mem, ty⟩
      simp only [h3EE, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> simp [Tls.ExtType.earlyData] at ty
  · intro h
    cases h

theorem h3Hello_extensions :
    findExt h3Hello.exts 16 = some [0, 3, 2, 0x68, 0x33] ∧
    findExt h3Hello.exts 57 = some (quicParams ++ [0x0f, 0x01, 0x01]) := by
  simp

theorem h3EE_parameters :
    findExt h3EE 57 = some (serverParams ++ [0x00, 0x08] ++ List.replicate 8 7 ++
      [0x0f, 0x08] ++ List.replicate 8 9) := by simp

#print axioms h3Codec_extensions
#print axioms h3Extension_cases
#print axioms h3Alpn_parses
#print axioms h3SendChecks
#print axioms h3Supported
#print axioms h3ServerSupported
#print axioms h3HelloOk
#print axioms h3EE_sent
#print axioms h3EE_ok
#print axioms h3Hello_extensions
#print axioms h3EE_parameters

end

end TlsEngine.QuicExample.H3
