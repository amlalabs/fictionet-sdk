import TlsCertificateX509
import TlsHistory

/-! # A TLS server accepts an X.509 client certificate, end to end

The non-vacuity check for the X.509 wiring of RFC 8446 sections 4.4.2.4
and 4.4.3, through a committed message. A server whose trust store holds the
anchor of the X.509 specification's example path (`X509Spec.Path.Examples`)
receives that path's leaf as a client Certificate, at a time inside the
leaf's validity:

* `certificateFailure` raises no alert: the certificate service validates
  the path;
* committing the Certificate keeps the effective key path validation
  returned in `State.peerKey`;
* the client's CertificateVerify passes `cvChecks`, whose signature check
  here accepts exactly that key.

The services meet `Supported`, whose `CertificateServicesOk` carries the
X.509 path contract.
-/

namespace TlsEngine.X509Example

open X509Spec.Path X509Spec.Path.TlsCertificate

set_option linter.unusedSimpArgs false

def store : TrustStore := ⟨[Examples.anchor], []⟩

def leafDer : Bytes := Examples.leaf.encode

theorem authenticated :
    ∃ result, Authenticated Examples.config store (Examples.day 2) .client [leafDer] result :=
  Examples.tls_client_leaf_authenticated

/-- The result path validation returns, and its effective key. -/
noncomputable def result : Result := authenticated.choose
noncomputable def key : Bytes := result.publicKey.der.encode

/-- The example services, with path validation by the choice service and a
CertificateVerify check that accepts only the validated key. -/
noncomputable def crypto : Crypto :=
  { HandshakeExample.crypto with
    x509 := HandshakeExample.x509Service Examples.config store
    verify := fun _ publicKey _ signature => decide (publicKey = key) && signature == [1] }

def config : Config :=
  { HandshakeExample.config with
    side := .server
    x509 := Examples.config
    trustStore := store
    utc := fun _ => Examples.day 2 }

/-- The server's CertificateRequest offers ed25519 (signature_algorithms). -/
def request : CertificateRequest := ⟨[], [⟨13, [0, 2, 8, 7]⟩]⟩

def certificate : Certificate := ⟨[], [⟨leafDer, []⟩]⟩

def verify : CertificateVerify := ⟨0x0807, [1]⟩

/-- After the server's Finished, waiting for the client's Certificate,
having negotiated X.509 (type 0) for it. -/
def waiting : State :=
  { phase := .clientStart, initialRequest := some request, peerCertificateType := 0 }

noncomputable def received : State :=
  commitMessage HandshakeExample.codec crypto config waiting .client (.certificate certificate)
    .clientVerify

theorem verdict : x509Validation crypto config waiting .client certificate = .ok result := by
  change HandshakeExample.x509Service Examples.config store (Examples.day 2)
    (x509Peer config .client) [leafDer] = .ok result
  have peer : x509Peer config .client = .client := by
    unfold x509Peer
    simp
  rw [peer]
  unfold HandshakeExample.x509Service
  simp only [authenticated, ↓reduceDIte]
  rfl

theorem peerSide : ¬ (Side.client = config.side) := by
  change ¬ (Side.client = Side.server)
  intro h
  cases h

theorem negotiated : certificateType config waiting .client = 0 := by
  unfold certificateType
  simp only [peerSide, ↓reduceIte]
  rfl

/-- Section 4.4.2.4: the validated path raises no certificate alert. -/
theorem accepted : certificateFailure crypto config waiting .client certificate = none := by
  have notOwn : ¬ (Side.client = config.side ∨
      (Side.client = Side.client ∧ certificate.certificateList = [])) := by
    intro h
    rcases h with h | ⟨_, h⟩
    · exact peerSide h
    · cases h
  unfold certificateFailure
  simp only [negotiated, verdict]
  split <;> rfl

theorem notConnected : ¬ (waiting.phase = .connected) := by
  change ¬ (Phase.clientStart = Phase.connected)
  intro h
  cases h

theorem received_peerKey : received.peerKey = certificateKey crypto config waiting .client certificate := by
  unfold received
  rw [commitMessage_proj State.peerKey (fun _ _ => rfl) (fun _ _ _ => rfl)]
  simp only [applyMessage, notConnected, peerSide, ↓reduceIte]

/-- Section 4.4.3: the effective key of the validated path is kept. -/
theorem keyKept : received.peerKey = some key := by
  rw [received_peerKey]
  unfold certificateKey peerKeyOf
  simp only [peerSide, ↓reduceIte, negotiated, verdict]
  rfl

/-- The kept key is the effective key of an authenticated path: the result
comes from a valid path from the stored anchor to the received leaf. -/
theorem keyFromPath :
    Authenticated Examples.config store (Examples.day 2) .client [leafDer] result ∧
      key = result.publicKey.der.encode :=
  ⟨authenticated.choose_spec, rfl⟩

theorem received_peerCertificate : received.peerCertificate = some certificate := by
  unfold received
  rw [commitMessage_proj State.peerCertificate (fun _ _ => rfl) (fun _ _ _ => rfl)]
  simp only [applyMessage, peerSide, notConnected, ↓reduceIte]

theorem received_phase : received.phase = .clientVerify := rfl

theorem received_request : received.initialRequest = some request := by
  unfold received
  rw [commit_initialRequest]
  rfl

theorem received_response : received.response = none := by
  unfold received
  rw [commit_response]
  simp only [notConnected, ↓reduceIte]
  rfl

theorem receivedNotConnected : ¬ (received.phase = .connected) := by
  rw [received_phase]
  intro h
  cases h

theorem authenticating :
    authenticationCertificate config received .client = some certificate := by
  unfold authenticationCertificate
  simp only [receivedNotConnected, peerSide, ↓reduceIte, received_peerCertificate]

theorem authenticatingKey : authenticationKey crypto config received .client = some key := by
  unfold authenticationKey
  simp only [receivedNotConnected, peerSide, ↓reduceIte, keyKept]

/-- Section 4.4.3: the client's CertificateVerify passes, checked against
the kept key. -/
theorem verified : Good (cvChecks HandshakeExample.codec crypto config received .client verify) := by
  intro check member
  simp only [cvChecks, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide⟩
  · exact ⟨certificate, ⟨leafDer, []⟩, [], authenticating, rfl, rfl⟩
  · intro _
    refine ⟨request, [0x0807], ?_, ⟨[0, 2, 8, 7], rfl, rfl⟩, List.mem_singleton_self _⟩
    rw [received_response, received_request]
    rfl
  · refine ⟨key, authenticatingKey, ?_⟩
    show (decide (key = key) && [1] == [1]) = true
    simp

/-- The example's services meet their contracts. -/
theorem services : Supported HandshakeExample.codec crypto config := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, ⟨c1, c2, c3, _, _, c6⟩, a16,
    a17, a18, a19, a20, a21, a22⟩ := HandshakeExample.supported
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
    ⟨c1, c2, c3, HandshakeExample.x509Service_ok _ _, ?_, c6⟩, a16, a17, a18, a19, a20,
    ⟨a21.recordBytes, a21.header, a21.expandLength, a21.hashLength, a21.hmacLength,
      a21.nonceParameters, a21.suiteHash⟩, a22.1, a22.2.1,
    fun _ h => by simp [config, HandshakeExample.config] at h, a22.2.2.2⟩
  intro alg publicKey tbs signature accepted
  rw [Examples.config_signature_oid accepted]
  decide

#print axioms accepted
#print axioms keyKept
#print axioms verified
#print axioms services

end TlsEngine.X509Example
