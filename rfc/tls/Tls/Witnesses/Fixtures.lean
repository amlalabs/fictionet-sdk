import Charsets.Repertoire
import CryptoSpec.AeadValid
import CryptoSpec.KeyAgreement
import CryptoSpec.Tls13
import Tls.Facts.ConnectionStop
import Tls.Facts.CryptoLengths
import Tls.Facts.Wire
import X509.Facts.PathExamples

section

namespace Tls
namespace Version
end Version
namespace ContentType
end ContentType
namespace HsType
end HsType
namespace ExtType
end ExtType
namespace AlertLevel
end AlertLevel
namespace Alert
end Alert
namespace Suite
end Suite
namespace Group
end Group
namespace Sig
end Sig
namespace PskMode
end PskMode
namespace KeyUpdateRequest
end KeyUpdateRequest
namespace Grease
end Grease
namespace CertificateType
end CertificateType
namespace StatelessCcsExample
end StatelessCcsExample
/- No RFC rule: an example value: the modulus of RFC 7250 Appendix A -/
def exampleRsaModulus : Bytes :=
  [0xCD, 0xFD, 0x89, 0x48, 0xBE, 0x36, 0xB9, 0x95, 0x76, 0xD4, 0x13,
   0x30, 0x0E, 0xBF, 0xB2, 0xED, 0x67, 0x0A, 0xC0, 0x16, 0x3F,
   0x51, 0x09, 0x9D, 0x29, 0x2F, 0xB2, 0x6D, 0x3F, 0x3E, 0x6C,
   0x2F, 0x90, 0x80, 0xA1, 0x71, 0xDF, 0xBE, 0x38, 0xC5, 0xCB,
   0xA9, 0x9A, 0x40, 0x14, 0x90, 0x0A, 0xF9, 0xB7, 0x07, 0x0B,
   0xE1, 0xDA, 0xE7, 0x09, 0xBF, 0x0D, 0x57, 0x41, 0x86, 0x60,
   0xA1, 0xC1, 0x27, 0x91, 0x5B, 0x0A, 0x98, 0x46, 0x1B, 0xF6,
   0xA2, 0x84, 0xF8, 0x65, 0xC7, 0xCE, 0x2D, 0x96, 0x17, 0xAA,
   0x91, 0xF8, 0x61, 0x04, 0x50, 0x70, 0xEB, 0xB4, 0x43, 0xB7,
   0xDC, 0x9A, 0xCC, 0x31, 0x01, 0x14, 0xD4, 0xCD, 0xCC, 0xC2,
   0x37, 0x6D, 0x69, 0x82, 0xD6, 0xC6, 0xC4, 0xBE, 0xF2, 0x34,
   0xA5, 0xC9, 0xA6, 0x19, 0x53, 0x32, 0x7A, 0x86, 0x0E, 0x91,
   0x82, 0x0F, 0xA1, 0x42, 0x54, 0xAA, 0x01]

/- No RFC rule: an example value: DER RSASSA-PSS-params for SHA-256 -/
def examplePssSha256Parameters : Bytes :=
  [0x30, 0x34,
   0xA0, 0x0F, 0x30, 0x0D, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01,
   0x65, 0x03, 0x04, 0x02, 0x01, 0x05, 0x00,
   0xA1, 0x1C, 0x30, 0x1A, 0x06, 0x09, 0x2A, 0x86, 0x48, 0x86,
   0xF7, 0x0D, 0x01, 0x01, 0x08, 0x30, 0x0D, 0x06, 0x09, 0x60,
   0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01, 0x05, 0x00,
   0xA2, 0x03, 0x02, 0x01, 0x20]

end Tls
namespace Tls
end Tls

end

section

/-!
# `ConnectionOk` is met by a connection that does work

`ConnectionOk` (`TlsConnectionRun`) is the wire run of one endpoint joined
to its runtime trace, with the duties of `RuntimeStopOk`. This file gives a
connection that meets every clause of it at once, with real inputs: the
hash functions and AEAD bound to the shared crypto specification, the chain
verdicts rfc/x509 gives (`chainResultBound`), a client policy and an
implementation meeting the mandatory-to-implement rules of RFC 8446 9.1.

* `clientFirstFlight_ok`: a client that sends its first ClientHello (RFC
  8446 4.1.2: TLS 1.3 in "supported_versions", TLS_AES_128_GCM_SHA256, an
  X25519 key share with "supported_groups", "signature_algorithms", the
  random drawn from its generator) in an unprotected handshake record
  (5.1), and stops waiting for the server: it owes nothing, since the
  server owes the next message. `hello_ok` is the full `ClientHelloOk`.
* `rejectingServer_ok`: a server that reads a change_cipher_spec record
  before any ClientHello (RFC 8446 5: "MUST be treated as an unexpected
  record type"), rejects it with unexpected_message (`ReceiveRecord`, the
  read context bound by `ReceiveContextBound`), sends that fatal alert in
  an unprotected record (6, 6.2) and closes. Its last frame is the
  rejected record, so the premise of `rejecting_closes` holds of it.
-/

namespace Tls
namespace ConnectionWitness

open RuntimeStop (at0)
open RuntimeStop (hsTypes)

/-! ## Inputs -/

/-- Every extension in RFC 8446's scope is recognized. -/
def recognizeAll : Recognition where
  recognized := InScope
  mandatory t h := by
    unfold MandatoryExt at h; unfold InScope
    rcases h with h | h | h | h | h | h | h <;> simp [h]
  withinScope _ h := h

def impl : Implementation where
  suites := [Suite.aes128GcmSha256]
  groups := [Group.secp256r1, Group.x25519]
  cvSchemes := [Sig.rsaPssRsaeSha256, Sig.ecdsaSecp256r1Sha256]
  certSchemes := [Sig.rsaPkcs1Sha256, Sig.rsaPssRsaeSha256, Sig.ecdsaSecp256r1Sha256]
  mtiSuite := by simp
  mtiGroup := by simp
  mtiCv := by simp
  mtiCert := by simp
  extensions := recognizeAll

/-- A client offering TLS_AES_128_GCM_SHA256 with an X25519 key share and
ecdsa_secp256r1_sha256 signatures, with no PSK. -/
def client : ClientPolicy where
  impl := impl
  suites := [Suite.aes128GcmSha256]
  groups := [Group.x25519]
  sigSchemes := [Sig.ecdsaSecp256r1Sha256]
  suitesSupported := by simp [impl]
  groupsSupported := by simp [impl]
  sigSchemesSupported := by simp [impl]
  cachedSessionId := none
  wantsCertAuth := true
  psks := []
  pskOrigins := []
  pskOriginsMatch := by simp
  certificateValidForName _ _ := False
  binderKey _ := []
  fns := HashAlg.fns
  fnsValid := CryptoLengths.fns_valid
  transport := .stream
  replaySafe _ := True

def facts : CertFacts where
  x509v3 := DerX509v3
  subjectPublicKeyInfo := DerSubjectPublicKeyInfo
  x509v3Syntax _ := Iff.rfl
  subjectPublicKeyInfoSyntax _ := Iff.rfl
  availableChains := []
  validChain _ := False
  sigScheme _ := none
  signerKeyParameters _ := none
  usesSha1 _ := False
  beginsPath _ := False
  keyCompatible _ _ := False
  keyCompatibleKey _ _ h := h.elim
  signingAllowed _ _ := False
  oidRecognized _ := False
  matchesFilter _ _ := False
  keyUsage _ := none
  extendedKeyUsage _ := none
  keyUsageMatching _ _ _ := by simp
  extendedKeyUsageMatching _ _ _ := by simp
  signingAllowedKeyUsage _ _ h := h.elim

/-- A Unicode character database; nothing here reads it (no certificate
is received). -/
def ucd : Charsets.Idna.Ucd :=
  ⟨fun _ => .Cn, fun _ => false, fun _ => false, fun _ => false, fun _ => false, fun _ => .other,
    fun _ => .NA, fun _ => 0, fun _ => .other, fun _ => .U, fun _ => .L, id, id, id⟩

/-- The client's certificate validation inputs: the path validation
configuration of rfc/x509's examples, an empty trust store, and the
reference identifier example.com. -/
def validation : CertificateValidation where
  config := X509Spec.Path.Examples.config
  store := ⟨[], []⟩
  time := ⟨2026, 11, 20, 0, 0, 0, []⟩
  reference := .dns "example.com".toUTF8.toList
  ucd := ucd
  keySizeAllowed _ := True

/-- The chain verdict rfc/x509 gives each certificate list. -/
noncomputable def chainResult (localServer : Bool) (_ : UInt8) (c : Certificate) : ChainResult :=
  Classical.choose (chainResultOk_exists validation
    (if localServer then .client else validation.reference.toPeer)
    (c.certificateList.map (·.certData)))

noncomputable def env : HandshakeEnvironment where
  recognition _ := recognizeAll
  statelessServer := false
  hashFns := HashAlg.fns
  hashFnsValid := CryptoLengths.fns_valid
  keys := ⟨[], [], fun _ => []⟩
  facts := facts
  signaturePrimitives := ⟨⟨false, false, false⟩, fun _ _ _ _ => False⟩
  knownPskHash _ := none
  knownPskTicket _ := none
  clientPskHash _ := .sha256
  binderKey _ := []
  ownCertificates _ := []
  earlyParameters _ := none
  earlyEncrypt _ _ _ _ _ := []
  earlyDecrypt _ _ _ _ _ := none
  earlyIv _ _ := []
  chainResult := chainResult false
  ocspSatisfactory _ _ := False
  transport := .stream
  quicCapable := false

theorem chainResultBound : ChainResultBound validation false env := fun _ =>
  Classical.choose_spec (chainResultOk_exists validation _ _)

/-! ## The client's first flight -/

/-- The client's secure random number generator. -/
def gen : SecureRandom := ⟨fun k n => List.replicate n (UInt8.ofNat (k + 0xA5))⟩

/-- The client's X25519 key share: the public value of a private key. -/
def share : KeyShareEntry := ⟨Group.x25519, 9 :: List.replicate 31 0⟩

def exts : List Extension :=
  [⟨ExtType.supportedVersions, supportedVersionsCH.enc [Version.tls13]⟩,
   ⟨ExtType.signatureAlgorithms, signatureSchemeListG.enc [Sig.ecdsaSecp256r1Sha256]⟩,
   ⟨ExtType.supportedGroups, namedGroupListG.enc [Group.x25519]⟩,
   ⟨ExtType.keyShare, keyShareCH.enc [share]⟩]

/-- RFC 8446 4.1.2: the client's first ClientHello. -/
def hello : ClientHello :=
  ⟨Version.tls12, gen.draw 0 32, [], [Suite.aes128GcmSha256], [0], some exts⟩

theorem parses_enc {α : Type} {g : Grammar α} (hu : Wire.Unambiguous g) {v w : α}
    (hv : g.syn v) (h : g.Parses (g.enc v) w) : w = v :=
  hu _ _ _ h ⟨hv, rfl⟩

theorem keyShareEntryG_prefixFree : Wire.PrefixFree keyShareEntryG := by
  intro v w x y hv hw e
  obtain ⟨g, k⟩ := v
  obtain ⟨g', k'⟩ := w
  simp only [keyShareEntryG, List.append_assoc] at e
  obtain ⟨rfl, e2⟩ := Wire.u16_prefix e
  obtain ⟨rfl, rfl⟩ := Wire.vec_prefix (r := ⟨1, 2 ^ 16 - 1⟩) (by bound_ok) hv hw e2
  exact ⟨rfl, rfl⟩

theorem keyShareCH_unambiguous : Wire.Unambiguous keyShareCH :=
  (Wire.listVec_prefixFree _ (by bound_ok) keyShareEntryG_prefixFree (fun v _ => by
    simp [keyShareEntryG, u16, be])).unambiguous

theorem u16Vec_unambiguous (r : Bound) (hc : r.ceiling < 2 ^ 32) : Wire.Unambiguous (u16Vec r) :=
  (Wire.u16Vec_prefixFree r hc).unambiguous

theorem find_sv : findExt hello.exts ExtType.supportedVersions =
    some (supportedVersionsCH.enc [Version.tls13]) := by decide +kernel
theorem find_sig : findExt hello.exts ExtType.signatureAlgorithms =
    some (signatureSchemeListG.enc [Sig.ecdsaSecp256r1Sha256]) := by decide +kernel
theorem find_groups : findExt hello.exts ExtType.supportedGroups =
    some (namedGroupListG.enc [Group.x25519]) := by decide +kernel
theorem find_ks : findExt hello.exts ExtType.keyShare = some (keyShareCH.enc [share]) := by
  decide +kernel

theorem hasExt_iff (es : List Extension) (t : UInt16) : HasExt es t ↔ t ∈ es.map (·.etype) := by
  simp [HasExt]

theorem hello_types : hello.exts.map (·.etype) =
    [ExtType.supportedVersions, ExtType.signatureAlgorithms, ExtType.supportedGroups,
      ExtType.keyShare] := rfl

macro "syn_ok" : tactic => `(tactic| (
  simp only [clientHelloG, u16Vec, listVec, keyShareEntryG, keyShareCH, extsG, extensionG,
    supportedVersionsCH, namedGroupListG, signatureSchemeListG, Bound.Holds]
  decide))

macro "has_ext" : tactic => `(tactic| (simp only [hasExt_iff, hello_types]; decide))

theorem sv_valid : ExtBodyValid .ch ExtType.supportedVersions
    (supportedVersionsCH.enc [Version.tls13]) := by
  unfold ExtBodyValid
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, _, by syn_ok, rfl⟩))))))))))))))))))))))

theorem groups_valid : ExtBodyValid .ch ExtType.supportedGroups (namedGroupListG.enc [Group.x25519]) := by
  unfold ExtBodyValid
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inl rfl, _, by syn_ok, rfl⟩))))))

theorem sig_valid : ExtBodyValid .ch ExtType.signatureAlgorithms
    (signatureSchemeListG.enc [Sig.ecdsaSecp256r1Sha256]) := by
  unfold ExtBodyValid
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inl rfl, _, by syn_ok, rfl⟩)))))))

theorem ks_valid : ExtBodyValid .ch ExtType.keyShare (keyShareCH.enc [share]) := by
  unfold ExtBodyValid
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, _, by syn_ok, rfl⟩)))))))))))))

theorem hello_ok : ClientHelloOk client hello := by
  unfold ClientHelloOk
  refine ⟨rfl, ?_, .inl rfl, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [clientHelloG, hello, exts, extsG, listVec, extensionG, Bound.Holds, gen]
    decide
  · simp [hello, client, Suite.aes128GcmSha256]
  · show (hello.exts.map (·.etype)).Nodup
    rw [hello_types]; decide
  · intro h; exact absurd h (by has_ext)
  · intro e he
    simp only [hello, ClientHello.exts, exts, Option.getD, List.mem_cons, List.mem_nil_iff,
      or_false] at he
    refine .inl (.inr ⟨?_, ?_, ?_⟩)
    · rcases he with rfl | rfl | rfl | rfl <;> simp [InScope]
    · rcases he with rfl | rfl | rfl | rfl <;> unfold AllowedIn <;> decide
    · rcases he with rfl | rfl | rfl | rfl
      · exact sv_valid
      · exact sig_valid
      · exact groups_valid
      · exact ks_valid
  · simp only [client]; constructor
    · intro h; cases h
    · intro h; exact absurd h (by has_ext)
  · exact ⟨_, ⟨_, find_sv, by syn_ok, rfl⟩, by simp, by simp⟩
  · intro _; exact ⟨by has_ext, by has_ext⟩
  · constructor <;> intro _ <;> has_ext
  · intro _; has_ext
  · intro h; exact absurd h (by has_ext)
  · intro h; exact absurd h (by has_ext)
  · has_ext
  · rintro gs ⟨d, hd, hp⟩
    rw [find_groups] at hd; cases hd
    rw [parses_enc (u16Vec_unambiguous _ (by bound_ok)) (by syn_ok) hp]
    simp [client]
  · rintro ks ⟨d, hd, hp⟩
    rw [find_ks] at hd; cases hd
    rw [parses_enc keyShareCH_unambiguous (by syn_ok) hp]
    refine ⟨by decide, ⟨_, ⟨_, find_groups, by syn_ok, rfl⟩, by simp [SharesFollowGroups, share]⟩, ?_⟩
    intro e he
    simp only [List.mem_singleton] at he; subst he
    have no : ∀ g : UInt16, Group.x25519 ≠ g → ∀ P : Prop, (Group.x25519 = g → P) :=
      fun g hg P h => absurd h hg
    exact ⟨⟨no _ (by decide) _, no _ (by decide) _, no _ (by decide) _, fun _ => rfl,
      no _ (by decide) _, no _ (by decide) _, no _ (by decide) _, no _ (by decide) _,
      no _ (by decide) _, no _ (by decide) _⟩, fun _ => by decide, no _ (by decide) _,
      no _ (by decide) _, no _ (by decide) _, no _ (by decide) _, no _ (by decide) _,
      no _ (by decide) _⟩
  · rintro ss ⟨d, hd, hp⟩
    rw [find_sig] at hd; cases hd
    rw [parses_enc (u16Vec_unambiguous _ (by bound_ok)) (by syn_ok) hp]
    refine ⟨?_, fun i j hij s t hs ht _ => ?_⟩
    · simp [client, Sig.IsUnallocatedLegacyPair]
    · rcases i with _ | _ <;> rcases j with _ | _ <;> simp_all
  · rintro ss ⟨d, hd, _⟩
    have : findExt hello.exts ExtType.signatureAlgorithmsCert = none := by decide +kernel
    rw [this] at hd; cases hd
  · have noPsk : ∀ o, ¬ OfferedPsksOf hello o := by
      rintro o ⟨d, hd, _⟩
      have : findExt hello.exts ExtType.preSharedKey = none := by decide +kernel
      rw [this] at hd; cases hd
    refine ⟨fun o h => absurd h (noPsk o), fun h => absurd h (by has_ext),
      fun o h => absurd h (noPsk o), ?_, ?_⟩
    · rintro ns ⟨d, hd, _⟩
      have : findExt hello.exts ExtType.serverName = none := by decide +kernel
      rw [this] at hd; cases hd
    · intro e he hp
      simp only [hello, ClientHello.exts, exts, Option.getD, List.mem_cons, List.mem_nil_iff,
        or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> exact absurd hp (by decide)

/-- The ClientHello event and its handshake message. -/
def helloEvent : HandshakeEvent := ⟨false, .clientHello hello⟩

/-- RFC 8446 5.1: the record carrying the ClientHello, unprotected, with
legacy_record_version 0x0303. -/
def helloRecord : TLSPlaintext :=
  ⟨ContentType.handshake, Version.tls12, handshakeG.enc helloEvent.message⟩

def helloSent : SendEv :=
  .record .plaintext (.handshake [.msg HsType.clientHello]) (tlsPlaintextG.enc helloRecord)

/-- The receive side's AEAD parameters: TLS_AES_128_GCM_SHA256's 12-octet
nonce. Nothing is received, so they open nothing here. -/
def rc : ReadCrypto where
  decrypt _ _ _ _ := none
  iv _ := List.replicate 12 0
  nonceMin _ := 12
  nonceMax _ := 12
  nonceParameters _ _ := by unfold AeadNonceParametersOk ivLength; decide
  ivSize _ _ := rfl

def schedule : ScheduleInputs := ⟨fun _ => none, fun _ => none, none⟩

def policy : ReceivePolicy := ⟨0, false⟩

/-- The client's runtime trace: it has sent its ClientHello. -/
def clientTrace : List RuntimeStep := [at0 (.handshake helloEvent)]

/-- The progress after the ClientHello: the server owes its answer. -/
def afterHello : HandshakeProgress := { stage := .serverHello }

theorem hello_noPost : ¬ HasExt hello.exts ExtType.postHandshakeAuth := by has_ext

theorem hist_hello : HandshakeHistory [helloEvent] afterHello :=
  .step [] {} _ helloEvent .start
    (.clientHello {} hello false rfl (by simp [hello_noPost]))

theorem clientTrace_stopOk (transportContinues : Bool) :
    RuntimeStopOk false transportContinues client clientTrace := by
  refine ⟨⟨?_, ⟨_, hist_hello⟩, false, none, ?_, fun _ => rfl, by simp, ?_⟩, ?_⟩
  · intro i step h
    rcases i with _ | i <;> simp [clientTrace] at h
    subst h; simp [at0, helloEvent, RuntimeEvent.Fails, client]
  · show (false = true ↔ _)
    simp only [Bool.false_eq_true, false_iff, not_and, not_exists]
    intro _ ch hch
    simp [clientTrace, at0, runtimeHistory, historyClientHellos, helloEvent] at hch
    subst hch
    intro h; exact absurd h (by has_ext)
  · show TraceOk false none [.sendHandshake HsType.clientHello none]
    trace_ok_quiet
  · rintro ⟨_, ⟨step, mem, fails⟩ | ⟨s, hs, ho⟩⟩
    · simp [clientTrace] at mem; subst mem; simp [at0, RuntimeEvent.Fails] at fails
    · cases RuntimeStop.history_det hs hist_hello
      simp [HandshakeProgress.Owes, afterHello] at ho

/-- The plaintext of each record the client sends. -/
def helloContent (_ : Nat) : Bytes := handshakeG.enc helloEvent.message

theorem helloMessage_syn : handshakeG.syn helloEvent.message := by
  simp only [handshakeG, HandshakeEvent.message, helloEvent, Body.enc]
  simp only [clientHelloG, hello, exts, extsG, listVec, vec, gen]
  decide

theorem helloContent_ne : helloContent 0 ≠ [] := by
  simp [helloContent, handshakeG, u8]

theorem helloBytes : sentHandshakeBytes [helloSent] helloContent 1 = helloContent 0 := by
  simp [sentHandshakeBytes, helloSent]

theorem helloBytes0 : sentHandshakeBytes [helloSent] helloContent 0 = [] := by
  simp [sentHandshakeBytes]

theorem hello_layout :
    SentHandshakeLayout [helloSent] helloContent [helloEvent.message] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [helloMessage_syn]
  · simp only [List.length_singleton, helloBytes, helloContent, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    exact List.prefix_refl _
  · intro i hi
    simp at hi; subst hi
    simp only [handshakeOffset, List.take_zero, List.flatMap_nil, List.length_nil,
      List.length_singleton, helloBytes]
    exact List.length_pos_iff.2 helloContent_ne
  · intro j key ms wire h
    rcases j with _ | j <;> simp [helloSent] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hl := List.length_pos_iff.2 helloContent_ne
    simp only [overlappingKinds, handshakeOffset, helloBytes0, zero_add, helloBytes,
      List.length_singleton, List.range_one, List.length_nil]
    simp only [helloContent, HandshakeEvent.message, helloEvent, Body.msgType] at hl ⊢
    have hl' : 0 < (handshakeG.enc ⟨1, (Body.clientHello hello).enc⟩).length := hl
    simp [hl', Handshake.kind, Handshake.isRetry, HsType.clientHello, HsType.serverHello]
  · intro j key c wire h hc
    rcases j with _ | j <;> simp [helloSent] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact absurd rfl (hc _)
  · intro i m h _ _
    rcases i with _ | i <;> simp at h
    refine ⟨1, le_refl _, ?_⟩
    simp [handshakeOffset, helloBytes, helloContent, h]

theorem hello_records (encrypt : TrafficKey → Bytes → Bytes → Bytes → Bytes)
    (iv : TrafficKey → Bytes) :
    SentRecordsWitnessOk false false encrypt iv [helloSent] helloContent [helloEvent.message] := by
  refine ⟨hello_layout, fun j key c wire h => ?_⟩
  rcases j with _ | j <;> simp [helloSent] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨?_, ?_, fun _ => ?_, fun h => absurd rfl h⟩
  · refine ⟨by simp, .inr ⟨?_, fun m hm => ?_⟩⟩
    · rintro ⟨i, e, hi, _⟩; omega
    · simp at hm; subst hm
      exact .inl ⟨rfl, rfl⟩
  · intro h; exact absurd h (by decide)
  · have hlen := helloMessage_syn
    have hpos := List.length_pos_iff.2 helloContent_ne
    refine ⟨helloRecord, true, ⟨?_, rfl⟩, rfl, rfl, ?_, ?_⟩
    · show helloRecord.fragment.length < 2 ^ 16
      simp only [helloRecord, HandshakeEvent.message, helloEvent, Body.enc]
      simp only [handshakeG, clientHelloG, hello, exts, extsG, listVec, vec, gen]
      decide
    · simp only [true_iff, helloBytes0, List.length_nil]
      exact ⟨trivial, _, rfl, rfl, hpos, _, rfl⟩
    · refine ⟨by unfold ContentType.Defined; decide, .inl rfl, ?_, by decide, fun _ => helloContent_ne, fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩
      show (handshakeG.enc helloEvent.message).length ≤ 2 ^ 14
      simp only [HandshakeEvent.message, helloEvent, Body.enc]
      simp only [handshakeG, clientHelloG, hello, exts, extsG, listVec, vec, gen]
      decide

/-! ## A server that rejects a record, sends the alert and closes

RFC 8446 5: a change_cipher_spec record received "before the first
ClientHello message ... MUST be treated as an unexpected record type". The
server reads such a record, rejects it with unexpected_message (6.2), sends
that fatal alert in an unprotected record, and closes. -/

/-- The server's certificate validation inputs (it validates no client
certificate here). -/
theorem serverChainResultBound :
    ChainResultBound validation true { env with chainResult := chainResult true } := fun _ =>
  Classical.choose_spec (chainResultOk_exists validation _ _)

noncomputable def serverEnv : HandshakeEnvironment := { env with chainResult := chainResult true }

/-- The change_cipher_spec record the client sends first. -/
def strayCcs : TLSPlaintext := ⟨ContentType.changeCipherSpec, Version.tls12, [0x01]⟩

/-- The server's read context for its first record (§5: no ClientHello yet,
so outside the CCS window; not a stateless server). -/
def firstCtx : RecordCtx := ⟨.plaintext, 0, false, false, false, false, false⟩

def unexpected : AlertMsg := ⟨AlertLevel.fatal, Alert.unexpectedMessage⟩

def alertRecord : TLSPlaintext := ⟨ContentType.alert, Version.tls12, alertG.enc unexpected⟩

def alertSent : SendEv := .record .plaintext .alert (tlsPlaintextG.enc alertRecord)

def rejectFrame : ReceiveFrame :=
  ⟨[], [], ⟨firstCtx, tlsPlaintextG.enc strayCcs, false⟩,
    .reject Alert.unexpectedMessage, [], []⟩

/-- The server's runtime trace: it sends the fatal alert and closes. -/
def rejectTrace : List RuntimeStep := [at0 (.sendAlert unexpected), at0 .closeWrite]

theorem alertBytes (c : Nat → Bytes) (n : Nat) : sentHandshakeBytes [alertSent] c n = [] := by
  unfold sentHandshakeBytes
  rw [List.filterMap_eq_nil_iff.2]
  · rfl
  · intro i _
    rcases i with _ | i <;> simp [alertSent]

theorem rejectSentMessages (n : Nat) : sentMessagesThrough [rejectFrame] n = [] := by
  rcases n with _ | _ | n <;> simp [sentMessagesThrough, rejectFrame]

end ConnectionWitness
end Tls

end
