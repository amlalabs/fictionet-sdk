import TlsQuicH3CryptoChecks

namespace TlsEngine.QuicExample.H3.Real

open HandshakeExample

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def serverDigest : Bytes :=
  asTls (CryptoSpec.hex "58de005db107b89135f7462c733dbfb439c6ba59dd945016c9e8b2bc2208b364")

def changedServerDigest : Bytes :=
  asTls (CryptoSpec.hex "539c76ea133cc1a62babe01a8e0780cd631721d1f292cb6701e4cb151254a672")

def serverFinishedKey : Bytes :=
  asTls (CryptoSpec.hex "d3cb7a961e5288ca835a2e43201c678626376bbc0b366a21fd15e7d1c8af0674")

def serverFinishedValue : Bytes :=
  [0xc7, 0xd9, 0x57, 0xc7, 0x49, 0x48, 0x42, 0x6b,
   0x08, 0x6d, 0x46, 0x30, 0x6b, 0x12, 0x2d, 0x0e,
   0xdb, 0xc4, 0x58, 0xbf, 0xee, 0x2d, 0x59, 0xf6,
   0x7a, 0xd4, 0xed, 0xbd, 0xb7, 0x57, 0x3a, 0x33]

def changedFinishedValue : Bytes :=
  asTls (CryptoSpec.hex "6313c0777bccbbb6cff092c5345c2fecfc8179cab20a0a780adf21c16037b564")

theorem verify_known : verify = ⟨0x0807, signatureValue⟩ := by
  change CertificateVerify.mk 0x0807 verify.signature = _
  rw [signature_known]

theorem changed_verify_known : changedVerify = ⟨0x0807, changedSignatureValue⟩ := by
  change CertificateVerify.mk 0x0807 changedVerify.signature = _
  rw [changed_signature_known]

theorem agreement_known :
    agreement h3Codec crypto config state1 serverHello = some (List.replicate 31 0 ++ [1]) := by
  change (if (29 : UInt16) = 29 ∧ Tls.ShareValid 29 (publicValue 29)
    then some (List.replicate 31 0 ++ [1]) else none) = _
  simp [publicValid]

theorem handshake_values :
    state2.clientHandshakeSecret = clientHandshakeValue ∧
      state2.serverHandshakeSecret = serverHandshakeValue := by
  have suite : crypto.suite serverHello.cipherSuite = some { info with hash := .sha256 } :=
    serverHello_suite
  have psk : selectedPsk h3Codec config (helloOf state1) serverHello = none := rfl
  change (installHandshake h3Codec crypto config state1 serverHello).clientHandshakeSecret = _ ∧
    (installHandshake h3Codec crypto config state1 serverHello).serverHandshakeSecret = _
  simp only [installHandshake, suite, psk, agreement_known, Option.map_none, Option.getD_none,
    Option.getD_some]
  change derive h3Codec crypto .sha256
      (extract crypto .sha256 (derive h3Codec crypto .sha256
        (extract crypto .sha256 (zeros .sha256) (zeros .sha256)) "derived" [])
        (List.replicate 31 0 ++ [1])) "c hs traffic"
        (encode (.clientHello h3Hello) ++ encode (.serverHello serverHello)) = _ ∧
    derive h3Codec crypto .sha256
      (extract crypto .sha256 (derive h3Codec crypto .sha256
        (extract crypto .sha256 (zeros .sha256) (zeros .sha256)) "derived" [])
        (List.replicate 31 0 ++ [1])) "s hs traffic"
        (encode (.clientHello h3Hello) ++ encode (.serverHello serverHello)) = _
  simp only [derive, extract, early_value certCrypto, empty_digest certCrypto,
    early_derived_value certCrypto, handshake_value certCrypto, hello_digest certCrypto,
    client_handshake_value certCrypto, server_handshake_value certCrypto, and_self]

set_option trace.profiler true in
theorem server_digest :
    crypto.hash .sha256 (authBytes ++ encode (.certificateVerify ⟨0x0807, signatureValue⟩)) =
      serverDigest := by decide +kernel

set_option trace.profiler true in
theorem changed_server_digest :
    crypto.hash .sha256 (changedAuthBytes ++
      encode (.certificateVerify ⟨0x0807, changedSignatureValue⟩)) = changedServerDigest := by
  decide +kernel

set_option trace.profiler true in
theorem finished_key :
    expandLabel h3Codec crypto .sha256 serverHandshakeValue (text "finished") [] 32 =
      serverFinishedKey := by decide +kernel

set_option trace.profiler true in
theorem finished_hmac :
    crypto.hmac .sha256 serverFinishedKey serverDigest = serverFinishedValue := by decide +kernel

set_option trace.profiler true in
theorem changed_finished_hmac :
    crypto.hmac .sha256 serverFinishedKey changedServerDigest = changedFinishedValue := by
  decide +kernel

theorem server_finished_known : serverFin = serverFinishedValue := by
  change finished h3Codec crypto .sha256 state2.serverHandshakeSecret
    (authBytes ++ encode (.certificateVerify verify)) = _
  rw [handshake_values.2, verify_known]
  simp only [finished, server_digest, Tls.HashAlg.length, finished_key, finished_hmac]

theorem changed_finished_known :
    finished h3Codec crypto changed5.hash (finishedBase changed5 .server)
      (authenticationTranscript changed5) = changedFinishedValue := by
  change finished h3Codec crypto .sha256 state2.serverHandshakeSecret
    (changedAuthBytes ++ encode (.certificateVerify changedVerify)) = _
  rw [handshake_values.2, changed_verify_known]
  simp only [finished, changed_server_digest, Tls.HashAlg.length, finished_key, changed_finished_hmac]

theorem old_finished_fault :
    fault (handshakeChecks h3Codec crypto config changed5 .server (.finished serverFin)) =
      some 51 := by
  have phase : changed5.phase = .serverFinished := rfl
  rw [server_finished_known]
  have length : serverFinishedValue.length = changed5.hash.length := rfl
  have wrong : serverFinishedValue ≠ finished h3Codec crypto changed5.hash
      (finishedBase changed5 .server) (authenticationTranscript changed5) := by
    rw [changed_finished_known]
    decide +kernel
  simp [handshakeChecks, messageChecks, fault, nextPhase, phase, length, wrong]

#print axioms verify_known
#print axioms changed_verify_known
#print axioms agreement_known
#print axioms handshake_values
#print axioms server_digest
#print axioms changed_server_digest
#print axioms finished_key
#print axioms finished_hmac
#print axioms changed_finished_hmac
#print axioms server_finished_known
#print axioms changed_finished_known
#print axioms old_finished_fault

end

end TlsEngine.QuicExample.H3.Real
