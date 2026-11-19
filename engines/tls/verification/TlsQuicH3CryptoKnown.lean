import TlsQuicH3CryptoStates

namespace TlsEngine.QuicExample.H3.Real

open HandshakeExample

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def authBytes : Bytes :=
  encode (.clientHello h3Hello) ++ encode (.serverHello serverHello) ++
    encode (.encryptedExtensions h3EE) ++ encode (.certificate certificate)

def changedAuthBytes : Bytes :=
  encode (.clientHello h3Hello) ++ encode (.serverHello serverHello) ++
    encode (.encryptedExtensions changedEE) ++ encode (.certificate certificate)

def authDigest : Bytes :=
  asTls (CryptoSpec.hex "681fc0ef20b78cbafb5ee020c52f208ba0f35426a5b486304287376a7004387f")

def changedAuthDigest : Bytes :=
  asTls (CryptoSpec.hex "79257303c0332d30924e20713cff15c5b94030a87ab574bbfcb31f67e3e27a93")

def signatureValue : Bytes :=
  asTls (CryptoSpec.hex ("a8afd4fda1dc65173ec092574d61045585c875c9675b7018ac29c18f9e688c915" ++
    "df69644f578b0c38ee042c528a391acba0fa838bb30009359d4848a3a63ff0b"))

def changedSignatureValue : Bytes :=
  asTls (CryptoSpec.hex ("78ee89263e3f21fd47aa1b8f434e3c8e59b1dea851eadb2d7f806871cc5d2eca1" ++
    "40e3f28a59c57f310b186cc513a10c6e1b41974f5343985ff31c757084bb200"))

theorem state4_transcript : authenticationTranscript state4 = authBytes := by rfl

theorem changed4_transcript : authenticationTranscript changed4 = changedAuthBytes := by rfl

set_option trace.profiler true in
theorem auth_digest : crypto.hash .sha256 authBytes = authDigest := by decide +kernel

set_option trace.profiler true in
theorem changed_auth_digest : crypto.hash .sha256 changedAuthBytes = changedAuthDigest := by
  decide +kernel

theorem cv_message :
    cvContent crypto state4 .server =
      List.replicate 64 32 ++ text "TLS 1.3, server CertificateVerify" ++ [0] ++ authDigest := by
  change List.replicate 64 32 ++ text "TLS 1.3, server CertificateVerify" ++ [0] ++
    crypto.hash .sha256 (authenticationTranscript state4) = _
  rw [state4_transcript, auth_digest]

theorem changed_cv_message :
    cvContent crypto changed4 .server =
      List.replicate 64 32 ++ text "TLS 1.3, server CertificateVerify" ++ [0] ++ changedAuthDigest := by
  change List.replicate 64 32 ++ text "TLS 1.3, server CertificateVerify" ++ [0] ++
    crypto.hash .sha256 (authenticationTranscript changed4) = _
  rw [changed4_transcript, changed_auth_digest]

set_option trace.profiler true in
theorem signature_known : verify.signature = signatureValue := by
  change crypto.sign 0x0807 (asTls h3SigningSeed) (cvContent crypto state4 .server) = _
  rw [cv_message]
  decide +kernel

set_option trace.profiler true in
theorem changed_signature_known : changedVerify.signature = changedSignatureValue := by
  change crypto.sign 0x0807 (asTls h3SigningSeed) (cvContent crypto changed4 .server) = _
  rw [changed_cv_message]
  decide +kernel

set_option trace.profiler true in
theorem signature_checked :
    crypto.verify verify.algorithm Credential.leaf.tbs.subjectPublicKeyInfo.der.encode
      (cvContent crypto state4 .server) verify.signature = true := by
  rw [cv_message, signature_known]
  decide +kernel

set_option trace.profiler true in
theorem changed_signature_checked :
    crypto.verify changedVerify.algorithm Credential.leaf.tbs.subjectPublicKeyInfo.der.encode
      (cvContent crypto changed4 .server) changedVerify.signature = true := by
  rw [changed_cv_message, changed_signature_known]
  decide +kernel

set_option trace.profiler true in
theorem old_signature_rejected :
    crypto.verify verify.algorithm Credential.leaf.tbs.subjectPublicKeyInfo.der.encode
      (cvContent crypto changed4 .server) verify.signature = false := by
  rw [changed_cv_message, signature_known]
  decide +kernel

#print axioms state4_transcript
#print axioms changed4_transcript
#print axioms auth_digest
#print axioms changed_auth_digest
#print axioms cv_message
#print axioms changed_cv_message
#print axioms signature_known
#print axioms changed_signature_known
#print axioms signature_checked
#print axioms changed_signature_checked
#print axioms old_signature_rejected

end

end TlsEngine.QuicExample.H3.Real
