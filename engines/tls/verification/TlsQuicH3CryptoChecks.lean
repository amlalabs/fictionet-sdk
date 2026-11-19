import TlsQuicH3CryptoKnown

namespace TlsEngine.QuicExample.H3.Real

open HandshakeExample

noncomputable section

set_option maxRecDepth 10000

theorem records : RecordServicesOk h3Codec crypto := withKdf_records certCrypto h3Records

theorem validation (c : State) :
    x509Validation crypto config c .server certificate = .ok Credential.result :=
  Credential.service_accepted

theorem certificate_accepted (c : State) (type0 : c.peerCertificateType = 0) :
    certificateFailure crypto config c .server certificate = none := by
  have side : config.side = .client := rfl
  simp [certificateFailure, certificateType, side, type0, validation]

theorem certificate_key (c : State) (type0 : c.peerCertificateType = 0) :
    certificateKey crypto config c .server certificate =
      some Credential.leaf.tbs.subjectPublicKeyInfo.der.encode := by
  have side : config.side = .client := rfl
  simp [certificateKey, peerKeyOf, certificateType, side, type0, certificate,
    validation, Credential.result_public_key]

theorem state4_key : state4.peerKey = some Credential.leaf.tbs.subjectPublicKeyInfo.der.encode := by
  change certificateKey crypto config state3 .server certificate = _
  exact certificate_key state3 rfl

theorem changed4_key : changed4.peerKey = some Credential.leaf.tbs.subjectPublicKeyInfo.der.encode := by
  change certificateKey crypto config changed3 .server certificate = _
  exact certificate_key changed3 rfl

theorem extracted_public_key :
    ed25519Octets Credential.result.publicKey.der.encode =
      some (asTls (CryptoSpec.ed25519PublicKey h3SigningSeed)) := by
  rw [Credential.result_public_key, h3Signing_publicKey]
  decide +kernel

theorem sent_hello_checks :
    Good (handshakeChecks h3Codec crypto config state0 .client (.clientHello h3Hello)) ∧
      SenderChecks h3Codec crypto config state0.nowMs state0 .client (.clientHello h3Hello) :=
  h3SendChecks

theorem server_hello_checks :
    Good (handshakeChecks h3Codec crypto config state1 .server (.serverHello serverHello)) :=
  clientTookChecks

theorem ee_checks :
    Good (handshakeChecks h3Codec crypto config state2 .server (.encryptedExtensions h3EE)) :=
  tookEEChecks

theorem changed_ee_checks :
    Good (handshakeChecks h3Codec crypto config state2 .server (.encryptedExtensions changedEE)) := by
  simpa [handshakeChecks, messageChecks, eeChecks, changedEE, h3EE, extChecks, extTypes,
    placements, interpreted, Responses, quicChecks, Has, findExt, h3Codec, h3Extension,
    retryCodec, retryExtension, extension] using ee_checks

theorem changed_parameters :
    findExt changedEE 57 = (findExt h3EE 57).map (fun bs => bs.take 25 ++ [8]) ∧
      (findExt h3EE 57).map (fun bs => bs.drop 25) = some [9] ∧
      changedEE.filter (fun e => e.etype != 57) = h3EE.filter (fun e => e.etype != 57) :=
  ⟨rfl, rfl, rfl⟩

theorem certificate_checks (c : State) (phase : c.phase = .serverAuth)
    (psk : c.selectedPsk = none) (type0 : c.peerCertificateType = 0) :
    Good (handshakeChecks h3Codec crypto config c .server (.certificate certificate)) := by
  classical
  have accepted := certificate_accepted c type0
  have syntax : crypto.certificateSyntax 0 Credential.leaf.encode = true := by
    change decide (Tls.DerX509v3 Credential.leaf.encode) = true
    exact decide_eq_true ⟨Credential.leaf.cert, ⟨Credential.leaf_syntax, rfl⟩, rfl⟩
  have side : config.side = .client := rfl
  simp [handshakeChecks, messageChecks, certificateChecks, accepted, goodCons, goodNil,
    nextPhase, phase, psk, certificate, certificateType, type0, side, syntax,
    extChecks, extTypes, Responses, ExtIs, findExt]

theorem verify_checks (c : State) (cv : CertificateVerify) (phase : c.phase = .serverVerify)
    (cert : c.peerCertificate = some certificate)
    (key : c.peerKey = some Credential.leaf.tbs.subjectPublicKeyInfo.der.encode)
    (algorithm : cv.algorithm = 0x0807)
    (checked : crypto.verify cv.algorithm Credential.leaf.tbs.subjectPublicKeyInfo.der.encode
      (cvContent crypto c .server) cv.signature = true) :
    Good (handshakeChecks h3Codec crypto config c .server (.certificateVerify cv)) := by
  have side : config.side = .client := rfl
  have compatible : crypto.keyCompatible Credential.leaf.encode cv.algorithm = true := rfl
  simp [handshakeChecks, messageChecks, cvChecks, goodCons, goodNil, nextPhase, phase,
    authenticationCertificate, authenticationKey, cert, key, algorithm, certificate,
    legacySignature, unallocatedSignature, side, compatible, checked]

theorem old_certificate_verify_fault :
    fault (handshakeChecks h3Codec crypto config changed4 .server
      (.certificateVerify verify)) = some 51 := by
  have phase : changed4.phase = .serverVerify := rfl
  have cert : authenticationCertificate config changed4 .server = some certificate := rfl
  have key : authenticationKey crypto config changed4 .server =
      some Credential.leaf.tbs.subjectPublicKeyInfo.der.encode := changed4_key
  have algorithm : verify.algorithm = 0x0807 := rfl
  have compatible : crypto.keyCompatible Credential.leaf.encode verify.algorithm = true := rfl
  simp [handshakeChecks, messageChecks, cvChecks, fault, nextPhase, phase, cert, key,
    certificate, algorithm, legacySignature, unallocatedSignature, compatible,
    old_signature_rejected]

#print axioms records
#print axioms validation
#print axioms certificate_accepted
#print axioms certificate_key
#print axioms state4_key
#print axioms changed4_key
#print axioms extracted_public_key
#print axioms sent_hello_checks
#print axioms server_hello_checks
#print axioms ee_checks
#print axioms changed_ee_checks
#print axioms changed_parameters
#print axioms certificate_checks
#print axioms verify_checks
#print axioms old_certificate_verify_fault

end

end TlsEngine.QuicExample.H3.Real
