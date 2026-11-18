import TlsEngineSpec
import X509TlsCertificate

/-! # The X.509 certificate services of a TLS endpoint

RFC 8446 section 4.4.2.4 sends a negotiated X.509 certificate_list (type 0)
to path validation, and section 4.6.1 lets a client resume only if the new
SNI value is valid for the server certificate of the original session. The
engine (`TlsEngineSpec`) calls `Crypto.certificate` for the first and
`Crypto.certNames` for the second. This module states what those services
must be, in terms of the X.509 specification's TLS contract
(`X509Spec.Path.TlsCertificate`):

* `Crypto.certificate` is a `ServiceOk` path validator for the configured
  path policy and trust store: every success is a valid path from a
  configured anchor to the first entry, for the peer's role and reference
  identity, and a success is returned whenever such a path exists.
* `Crypto.certNames` accepts a saved chain for a name only when its leaf
  is a valid certificate whose subjectAltName matches that DNS name
  (`SavedDnsIdentity`).

The contract lives here rather than in `Supported` because the X.509 TLS
contract imports the domain-name matching library, which brings in Mathlib;
the engine specification and its proofs stay free of it.
-/

namespace TlsEngine

open X509Spec.Path.TlsCertificate

/-- RFC 8446 sections 4.4.2.4 and 4.6.1: the X.509 services contract. -/
def X509ServicesOk (k : Crypto) (cfg : Config) : Prop :=
  ServiceOk cfg.x509 cfg.trust k.certificate ∧
  ∀ chain reference, k.certNames chain reference = true →
    SavedDnsIdentity cfg.x509.recognition chain reference

open scoped Classical in
/-- A certificate service exists for every path configuration and trust
store: the one that returns the result of some valid path whenever one
exists, and refuses with bad_certificate otherwise. -/
noncomputable def x509ChoiceService (pc : X509Spec.Path.Config) (store : TrustStore) :
    X509Spec.DateTime → Peer → List Bytes → Except UInt8 X509Spec.Path.Result :=
  fun time peer entries =>
    if h : ∃ result, Authenticated pc store time peer entries result
    then .ok (Classical.choose h) else .error 42

/-- `ServiceOk` is satisfiable for every path configuration and store. -/
theorem x509ChoiceService_ok (pc : X509Spec.Path.Config) (store : TrustStore) :
    ServiceOk pc store (x509ChoiceService pc store) where
  sound time peer entries result checked := by
    unfold x509ChoiceService at checked
    split at checked
    · rename_i h
      cases checked
      exact Classical.choose_spec h
    · cases checked
  complete time peer entries exists_ := by
    refine ⟨Classical.choose exists_, ?_⟩
    unfold x509ChoiceService
    simp [exists_]

/-- With no trust anchors no path validates, so a service that always
refuses is the complete and sound one. -/
theorem refusing_ok (pc : X509Spec.Path.Config) (intermediates : List Bytes) :
    ServiceOk pc ⟨[], intermediates⟩
      (fun _ _ _ => (.error 42 : Except UInt8 X509Spec.Path.Result)) where
  sound _ _ _ _ checked := by cases checked
  complete _ _ _ exists_ := by
    obtain ⟨_, anchor, _, ⟨member, _⟩, _⟩ := exists_
    cases member

/-- The hypotheses are met: the example endpoint's services satisfy the
X.509 contract as well as `Supported`. -/
theorem HandshakeExample.x509Services :
    Supported HandshakeExample.codec HandshakeExample.crypto HandshakeExample.config ∧
      X509ServicesOk HandshakeExample.crypto HandshakeExample.config :=
  ⟨HandshakeExample.supported, by
    simp only [HandshakeExample.config, HandshakeExample.crypto, HandshakeExample.trust]
    exact refusing_ok _ [],
    fun _ _ accepted => by cases accepted⟩

#print axioms HandshakeExample.x509Services

end TlsEngine
