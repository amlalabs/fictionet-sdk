import TlsHistory

/-! # Why `Supported` has `CredentialsOk`

Fable's decision on `client_flight_enabled` (2026-11-18), findings 4, 5 and
6: without a law on the credentials and the signing service, a client that
sent a nonempty Certificate has no CertificateVerify, and its only way out
is an internal failure. Each theorem below says that, for any codec, crypto
and configuration, no `.send (.certificateVerify cv)` step exists when the
law's part fails for every credential; the `not_supported_*` theorems say
`CredentialsOk` (so `Supported`) excludes each case.

- Finding 4: `cvChecks`' fourth check asks `k.verify` to accept the
  signature `SentVerify` fixes as `k.sign …` (RFC 8446 section 4.4.3).
- Finding 5: `opaque signature<0..2^16-1>` (section 4.4.3) bounds the
  signature's length, and `Step.send` needs the message encodable.
- Finding 6: `cvChecks`' first check refuses RSASSA-PKCS1-v1_5 and SHA-1
  schemes (sections 4.2.3 and 4.4.3), and `SentVerify` picks the scheme from
  the credential's `schemes`.
-/

namespace TlsEngine

theorem messageChecks_certificateVerify (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (s : Side) (cv : CertificateVerify) :
    handshakeChecks w k cfg c s (.certificateVerify cv) =
      [(((nextPhase w c s (.certificateVerify cv)).isSome : Prop), (10 : UInt8))] ++
        cvChecks w k cfg c s cv := rfl

/-- The pieces of a CertificateVerify send: its checks, its sender rule and
its encoding. -/
theorem Step.send_certificateVerify {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {cv : CertificateVerify} {effects : List Effect}
    (step : Step w k cfg c (.send (.certificateVerify cv)) d effects) :
    (legacySignature cv.algorithm = false ∧ unallocatedSignature cv.algorithm = false) ∧
      (∃ key, authenticationKey k cfg c cfg.side = some key ∧
        k.verify cv.algorithm key (cvContent k c cfg.side) cv.signature = true) ∧
      SentVerify w k cfg c cfg.side cv ∧ w.encodable (.certificateVerify cv) := by
  cases step with
  | send _ _ _ _ _ _ _ _ checked sender encodable =>
    have all := checked
    simp only [Good, messageChecks_certificateVerify, cvChecks, List.singleton_append,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at all
    exact ⟨all.2.1, all.2.2.2.2, sender, encodable⟩

/-- Finding 4: with a `verify` that accepts nothing, no CertificateVerify is
sent. -/
theorem Step.no_certificateVerify_of_verify {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {cv : CertificateVerify} {effects : List Effect}
    (rejects : ∀ s key content signature, k.verify s key content signature = false)
    (step : Step w k cfg c (.send (.certificateVerify cv)) d effects) : False := by
  obtain ⟨_, ⟨key, _, accepted⟩, _, _⟩ := step.send_certificateVerify
  rw [rejects] at accepted
  cases accepted

/-- Finding 5: when every credential's signatures are longer than
`2^16 - 1` octets, no CertificateVerify is sent. -/
theorem Step.no_certificateVerify_of_long {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {cv : CertificateVerify} {effects : List Effect}
    (long : ∀ cred ∈ cfg.credentials, ∀ s content, 2 ^ 16 ≤ (k.sign s cred.signingKey content).length)
    (step : Step w k cfg c (.send (.certificateVerify cv)) d effects) : False := by
  obtain ⟨_, _, ⟨cred, member, _, _, _, _, signature, _⟩, encodable⟩ := step.send_certificateVerify
  have fits := encodable.1
  simp only [Tls.Body.syn, Tls.certificateVerifyG, Tls.Bound.Holds] at fits
  have := long cred member cv.algorithm (cvContent k c cfg.side)
  rw [← signature] at this
  omega

/-- Finding 6: when every credential's schemes are legacy schemes, no
CertificateVerify is sent. -/
theorem Step.no_certificateVerify_of_legacy {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {cv : CertificateVerify} {effects : List Effect}
    (legacy : ∀ cred ∈ cfg.credentials, ∀ s ∈ cred.schemes, legacySignature s = true)
    (step : Step w k cfg c (.send (.certificateVerify cv)) d effects) : False := by
  obtain ⟨⟨first, _⟩, _, ⟨cred, member, _, _, _, scheme, _⟩, _⟩ := step.send_certificateVerify
  rw [legacy cred member _ scheme] at first
  cases first

/-- A credential with a leaf, a scheme and a key compatible with it. -/
def HasSigner (k : Crypto) (cfg : Config) : Prop :=
  ∃ cred ∈ cfg.credentials, ∃ s ∈ cred.schemes, ∃ leaf rest,
    cred.chain = leaf :: rest ∧ k.keyCompatible leaf s = true

theorem not_supported_of_verify {w : Codec} {k : Crypto} {cfg : Config} (signer : HasSigner k cfg)
    (rejects : ∀ s key content signature, k.verify s key content signature = false) :
    ¬ Supported w k cfg := by
  intro supported
  obtain ⟨cred, member, s, scheme, leaf, rest, chain, compatible⟩ := signer
  have := ((supported.credentialsOk cred member s scheme).2.2 leaf rest chain compatible []).1
  rw [rejects] at this
  cases this

theorem not_supported_of_long {w : Codec} {k : Crypto} {cfg : Config} (signer : HasSigner k cfg)
    (long : ∀ cred ∈ cfg.credentials, ∀ s content, 2 ^ 16 ≤ (k.sign s cred.signingKey content).length) :
    ¬ Supported w k cfg := by
  intro supported
  obtain ⟨cred, member, s, scheme, leaf, rest, chain, compatible⟩ := signer
  have := ((supported.credentialsOk cred member s scheme).2.2 leaf rest chain compatible []).2
  have := long cred member s []
  omega

theorem not_supported_of_legacy {w : Codec} {k : Crypto} {cfg : Config} {cred : Credential}
    (member : cred ∈ cfg.credentials) {s : UInt16} (scheme : s ∈ cred.schemes)
    (legacy : legacySignature s = true) : ¬ Supported w k cfg := by
  intro supported
  have := (supported.credentialsOk cred member s scheme).1
  rw [legacy] at this
  cases this

/-- The size boundary of section 4.4.3: a signature of `2^16 - 1` octets
fits, one of `2^16` does not. -/
example : Tls.certificateVerifyG.syn ⟨0x0807, List.replicate (2 ^ 16 - 1) 0⟩ := by
  simp only [Tls.certificateVerifyG, Tls.Bound.Holds, List.length_replicate]
  omega

example : ¬ Tls.certificateVerifyG.syn ⟨0x0807, List.replicate (2 ^ 16) 0⟩ := by
  simp only [Tls.certificateVerifyG, Tls.Bound.Holds, List.length_replicate]
  omega

#print axioms Step.no_certificateVerify_of_verify
#print axioms Step.no_certificateVerify_of_long
#print axioms Step.no_certificateVerify_of_legacy
#print axioms not_supported_of_verify
#print axioms not_supported_of_long
#print axioms not_supported_of_legacy

end TlsEngine
