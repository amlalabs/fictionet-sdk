import TlsRetryExample

/-! # A PSK-only ClientHello answered with a HelloRetryRequest

The PSK branch of `RetryOpen` is met: a server configured with one external
PSK holds a ClientHello that offers that PSK with psk_ke and a valid binder,
and sends neither "signature_algorithms" nor "supported_groups". The cookie
HelloRetryRequest it sends is a reply `Tls.ServerReplyOk` allows: the PSK is
the key exchange left open (RFC 8446 sections 4.1.1, 4.2.3, 4.2.9 and
4.2.11). This meets the hypotheses of `BinderPsk.keyChoice` and of the PSK
branch of `SentServerHello.retryReplyOk`.
-/

namespace TlsEngine

namespace HandshakeExample

section

/-- The offered PSK: one external identity, and its binder, which under the
example's crypto services is 32 zero octets. -/
def offered : Tls.OfferedPsks := ⟨[⟨[1], 0⟩], [List.replicate 32 0]⟩

/-- `offered` on the wire (RFC 8446 section 4.2.11). -/
def offeredBytes : Bytes :=
  [0, 7, 0, 1, 1, 0, 0, 0, 0, 0, 33, 32] ++ List.replicate 32 0

/-- The example codec, also decoding the offer and psk_ke alone. -/
def pskExtension (place : Place) (kind : UInt16) (bytes : Bytes) : Option ExtValue :=
  match place, kind with
  | .ch, 41 => if bytes = offeredBytes then some (.offeredPsks offered) else none
  | .ch, 45 => if bytes = [1, 0] then some (.modes [0]) else none
  | _, _ => retryExtension place kind bytes

def pskCodec : Codec := { retryCodec with extension := pskExtension }

theorem offeredParses : Tls.offeredPsksG.Parses offeredBytes offered := by
  simp +decide [Tls.offeredPsksG, Tls.identitiesG, Tls.bindersG, Tls.pskIdentityG, Tls.listVec,
    Tls.opaqueVec, Tls.vec, Tls.Grammar.Parses, Tls.Bound.Holds, Tls.u32, Tls.be, offered]

theorem modesParses : Tls.pskModesG.Parses [1, 0] [0] := by
  simp +decide [Tls.pskModesG, Tls.u8Vec, Tls.Grammar.Parses, Tls.Bound.Holds]

theorem pskExtension_cases {p : Place} {t : UInt16} {b : Bytes} {v : ExtValue}
    (h : pskExtension p t b = some v) :
    (p = .ch ∧ t = 41 ∧ b = offeredBytes ∧ v = .offeredPsks offered) ∨
    (p = .ch ∧ t = 45 ∧ b = [1, 0] ∧ v = .modes [0]) ∨
    retryExtension p t b = some v := by
  unfold pskExtension at h
  split at h
  · split at h
    · cases h; exact Or.inl ⟨rfl, rfl, by assumption, rfl⟩
    · cases h
  · split at h
    · cases h; exact Or.inr (Or.inl ⟨rfl, rfl, by assumption, rfl⟩)
    · cases h
  · exact Or.inr (Or.inr h)

theorem pskExtension_old {p : Place} {t : UInt16} {b : Bytes} {v : ExtValue}
    (h : retryExtension p t b = some v) : pskExtension p t b = some v := by
  unfold pskExtension
  split
  · simp [retryExtension, extension] at h
  · simp [retryExtension, extension] at h
  · exact h

theorem pskCodec_extensions : CodecExtensions pskCodec := by
  have old := retryCodec_extensions
  constructor
  · intro p t b v inter dec
    rcases pskExtension_cases dec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | h
    · exact ⟨rfl, rfl, offeredParses⟩
    · exact ⟨rfl, rfl, modesParses⟩
    · exact old.sound p t b v inter h
  · intro p t b v inter dec
    rcases pskExtension_cases dec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | h
    · rfl
    · rfl
    · exact pskExtension_old (old.context p t b v inter h)

/-- The example's external PSK, for SHA-256. -/
def externalPsk : Psk :=
  { identity := [1], secret := [], hash := .sha256, external := true, issuedAt := 0,
    lifetime := 0, ageAdd := 0, earlyLimit := 0, suite := 0x1301, alpn := none,
    serverName := [], certificateChain := [], externallySharedNames := [] }

/-- The example's server configuration with the external PSK and no credential. -/
def pskConfig : Config := { serverConfig with credentials := [], psks := [externalPsk] }

theorem pskSupported : Supported pskCodec crypto pskConfig := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21, _, a23⟩ := retrySupported
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, ⟨a21.1, a21.2, a21.3, a21.4, a21.5, a21.6, a21.7⟩, pskCodec_extensions, a23⟩

/-- A ClientHello offering only the external PSK with psk_ke: no
"signature_algorithms", "supported_groups" or "key_share". -/
def pskHello : ClientHello :=
  ⟨0x0303, List.replicate 32 0, [], [0x1301], [0], some [
    ⟨43, [2, 3, 4]⟩, ⟨45, [1, 0]⟩, ⟨41, offeredBytes⟩]⟩

/-- A server that accepted `pskHello`. -/
def pskAnswering : State :=
  { phase := .answerHello, firstHello := some pskHello, hello := some pskHello }

attribute [local simp] pskCodec pskExtension pskConfig pskHello pskAnswering externalPsk offered
  offeredBytes
attribute [local simp] crypto info retryRequest cookieBytes Tls.ClientHello.exts
  Tls.ServerHello.exts retryCodec retryExtension extension findExt Has ExtIs offered grouped modes
  helloOf Tls.HashAlg.length Tls.suiteHash
attribute [local simp] goodNil goodCons handshakeChecks messageChecks quicChecks Tls.QuicExt commonHelloChecks
  RetryChecks extChecks extTypes placements interpreted Responses

/-- RFC 8446 sections 4.2.9, 4.2.11 and 4.2.11.2: the offered PSK at index 0
is configured, external, compatible with suite 0x1301, offered with psk_ke,
and its binder validates. -/
theorem pskBinder : BinderPsk pskCodec crypto pskConfig pskAnswering 0 := by
  refine ⟨offered, ⟨[1], 0⟩, externalPsk, 0x1301, { info with hash := .sha256 }, ?eo, rfl,
    ?known, Or.inl rfl, ?valid, ?inCfg, ?inHello, ?suite, rfl, Or.inl ⟨[0], ?modes, by simp⟩⟩
  case eo => simp +decide
  case known => simp +decide
  case valid => simp +decide
  case inCfg => simp +decide
  case inHello => simp +decide
  case suite => simp +decide
  case modes => simp +decide

/-- The hypotheses of `BinderPsk.keyChoice` are met: the PSK is a key
exchange choice of the engine's server policy. -/
theorem pskKeyChoice :
    ∃ s kc, s ∈ (helloOf pskAnswering).cipherSuites ∧ s ∈ pskConfig.suites ∧
      Tls.KeyChoiceOk (answerPolicy pskCodec crypto pskConfig pskSupported.records pskAnswering
        none) (helloOf pskAnswering) s kc ∧ kc.psk? = some 0 :=
  BinderPsk.keyChoice pskSupported none pskBinder

#print axioms pskKeyChoice

theorem pskRetryChecks :
    Good (handshakeChecks pskCodec crypto pskConfig pskAnswering .server
      (.serverHello retryRequest)) ∧
    SentServerHello pskCodec crypto pskConfig pskAnswering retryRequest := by
  simp +decide [serverConfig, SentServerHello, RetryChanges, RetryAsks]
  exact ⟨Or.inr ⟨0, pskBinder⟩, retryRequest_bodies⟩

/-- The hypotheses of `SentServerHello.retryReplyOk` are met through its PSK
branch: the server answers the PSK-only hello with the cookie
HelloRetryRequest, and no MUST-abort applies, though the hello has neither
"signature_algorithms" nor a group the server supports. -/
theorem pskRetryReplyOk :
    Tls.ServerReplyOk (answerPolicy pskCodec crypto pskConfig pskSupported.records pskAnswering
      none) pskAnswering.retry pskHello (.retry retryRequest) :=
  SentServerHello.retryReplyOk (c := pskAnswering) pskSupported (by simp +decide) rfl
    pskRetryChecks.1 ⟨pskRetryChecks.2, fun h => absurd (by simp [serverConfig, config]) h⟩
    (by simpa using retryRequest_encodable)

#print axioms pskRetryReplyOk

end

end HandshakeExample

end TlsEngine
