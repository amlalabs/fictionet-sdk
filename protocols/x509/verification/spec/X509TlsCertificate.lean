import X509PathProofs
import DomainNames

/-!
The X.509 contract for TLS 1.3 certificate authentication. The caller
supplies a trusted UTC time and trust store. The first CertificateEntry
is the target. Other entries can be unordered or unused. A selected
path is checked in issuer-to-target order. TLS CertificateVerify remains
a separate proof of possession of the returned key.
-/

namespace X509Spec.Path.TlsCertificate

inductive Peer where
  | serverDns (reference : Bytes)
  | serverIp (reference : Bytes)
  | client
  deriving Repr

def Peer.purpose : Peer → Oid
  | .serverDns .. | .serverIp .. => oidKpServerAuth
  | .client => oidKpClientAuth

def dnsBytes (bytes : Bytes) : Wire.Bytes :=
  bytes.map fun byte => Wire.byte byte.toNat

/-- Use the configured reference identifier, with DNS names restricted
to subjectAltName and whole-leftmost-label wildcards. IP references are
the binary address and must match a SAN of the same address family. -/
def Peer.matches (peer : Peer) (cert : Parsed) : Prop :=
  match peer with
  | .serverDns reference => ∃ presented, cert.SubjectAltName (.dNSName presented) ∧
      DomainNames.dnsIdMatch DomainNames.wholeLeftmost (dnsBytes presented) (dnsBytes reference)
  | .serverIp reference => (reference.length = 4 ∨ reference.length = 16) ∧
      cert.SubjectAltName (.iPAddress reference)
  | .client => True

def signingAllowed (peer : Peer) (cert : Parsed) : Prop :=
  KeyUsageAllows cert .digitalSignature ∧
    ∀ purposes, cert.HasV (.extKeyUsage purposes) →
      peer.purpose ∈ purposes ∨ oidAnyExtendedKeyUsage ∈ purposes

structure TrustStore where
  anchors : List TrustAnchor
  /-- Optional locally available intermediate certificate bytes. -/
  intermediates : List Bytes := []

/-- The TLS boundary relates the exact DER received on the wire to its
decoded target. Intermediates can only come from the wire or local store.
Certificate bytes from a peer never become trust anchors. -/
def SelectedPath (store : TrustStore) (entries : List Bytes)
    (anchor : TrustAnchor) (path : Candidate) : Prop :=
  anchor ∈ store.anchors ∧
    ∃ rest, entries = path.target.encode :: rest ∧
      path.target.tbs.version = 2 ∧
      ∀ ca ∈ path.intermediates, ca.encode ∈ rest ∨ ca.encode ∈ store.intermediates

def Authenticated (cfg : Config) (store : TrustStore) (time : DateTime)
    (peer : Peer) (entries : List Bytes) (result : Result) : Prop :=
  ∃ anchor path, SelectedPath store entries anchor path ∧
    Validates cfg anchor time path result ∧
    peer.matches path.target ∧ signingAllowed peer path.target

/-- A TLS certificate service may choose any valid path. Its successful
result must come from that path, and it must succeed when a valid path
exists among the configured and presented inputs. A failure it reports
falls in one of three categories, each with its evidence (section 6.1):
* no trusted chain: `pathInput`, only when no path can be selected from
  the trust store and the presented certificates;
* a failed path: the failure `validate` gives for a path the service could
  have selected, so it cannot report `revoked` (section 6.1.3(a)(3)) unless
  a selectable path fails with it;
* a valid path whose target fails the peer's identity or key usage:
  `identity`. -/
structure ServiceOk (cfg : Config) (store : TrustStore)
    (check : DateTime → Peer → List Bytes → Except Failure Result) : Prop where
  sound : ∀ time peer entries result, check time peer entries = .ok result →
    Authenticated cfg store time peer entries result
  complete : ∀ time peer entries, (∃ result, Authenticated cfg store time peer entries result) →
    ∃ result, check time peer entries = .ok result
  failure : ∀ time peer entries f, check time peer entries = .error f →
    (f = .pathInput ∧ ¬ ∃ anchor path, SelectedPath store entries anchor path) ∨
      (∃ anchor path, SelectedPath store entries anchor path ∧
        validate cfg anchor time path = .error f) ∨
      (f = .identity ∧ ∃ anchor path result, SelectedPath store entries anchor path ∧
        Validates cfg anchor time path result ∧
        ¬ (peer.matches path.target ∧ signingAllowed peer path.target))

/-- The DNS-only identity check for the saved leaf of a previously
authenticated TLS session. The caller preserves that session binding. -/
def SavedDnsIdentity (recognition : Recognition) (entries : List Bytes)
    (reference : Bytes) : Prop :=
  ∃ leaf rest, entries = leaf.encode :: rest ∧ leaf.Valid recognition ∧
    (Peer.serverDns reference).matches leaf

theorem selectedPath_target_bytes {store entries anchor path}
    (selected : SelectedPath store entries anchor path) :
    entries.head? = some path.target.encode := by
  obtain ⟨_, rest, rfl, _, _⟩ := selected
  rfl

/-- TLS consumes the exact leaf and subject key established by path
validation. Parameter inheritance is carried by the effective key. -/
theorem authenticated_leaf_key {cfg store time peer entries result}
    (accepted : Authenticated cfg store time peer entries result) :
    ∃ leaf, entries.head? = some leaf.encode ∧ leaf.Valid cfg.recognition ∧
      result.publicKey.subjectPublicKey = leaf.tbs.subjectPublicKeyInfo.subjectPublicKey ∧
      result.publicKey.algorithm.algorithm = leaf.tbs.subjectPublicKeyInfo.algorithm.algorithm ∧
      peer.matches leaf ∧ signingAllowed peer leaf := by
  obtain ⟨_, path, selected, ⟨_, processed⟩, identity, usage⟩ := accepted
  have key := processed_target_key processed
  exact ⟨path.target, selectedPath_target_bytes selected, processed_target_decoded processed,
    key.1, key.2, identity, usage⟩

end X509Spec.Path.TlsCertificate
