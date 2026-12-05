import Tls.Spec.SenderImplementation

section
namespace Tls

/-! ## Implementation -/

/- RFC text (verbatim):
RFC 8446 9.1:
   A TLS-compliant application MUST implement the TLS_AES_128_GCM_SHA256
   [GCM] cipher suite and SHOULD implement the TLS_AES_256_GCM_SHA384
   [GCM] and TLS_CHACHA20_POLY1305_SHA256 [RFC8439] cipher suites (see
   Appendix B.4).
-/
/-- §9.1: the implementation offers TLS_AES_256_GCM_SHA384 and
TLS_CHACHA20_POLY1305_SHA256. -/
def SuitesShould (impl : Implementation) : Prop :=
  Suite.aes256GcmSha384 ∈ impl.suites ∧ Suite.chacha20Poly1305Sha256 ∈ impl.suites

/- RFC text (verbatim):
RFC 8446 9.1:
   A TLS-compliant application MUST support digital signatures with
   rsa_pkcs1_sha256 (for certificates), rsa_pss_rsae_sha256 (for
   CertificateVerify and certificates), and ecdsa_secp256r1_sha256.  A
   TLS-compliant application MUST support key exchange with secp256r1
   (NIST P-256) and SHOULD support key exchange with X25519 [RFC7748].
-/
/-- §9.1: the implementation supports key exchange with X25519. -/
def X25519Should (impl : Implementation) : Prop := Group.x25519 ∈ impl.groups

end Tls

end
