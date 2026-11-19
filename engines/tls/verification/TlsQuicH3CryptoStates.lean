import TlsQuicH3CryptoCredential
import TlsQuicH3CryptoValues

namespace TlsEngine.QuicExample.H3.Real

open HandshakeExample

noncomputable section

def ed25519Octets (key : Bytes) : Option Bytes :=
  if key.length = 44 ∧
      key.take 12 = [0x30, 0x2a, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x03, 0x21, 0] then
    some (key.drop 12)
  else none

def crypto : Crypto :=
  { withKdf certCrypto with
    x509 := Credential.service
    sign := fun algorithm seed message =>
      if algorithm = 0x0807 ∧ seed.length = 32 then
        asTls (CryptoSpec.ed25519Sign (asWire seed) (asWire message))
      else []
    verify := fun algorithm key message signature =>
      match ed25519Octets key with
      | some publicKey => algorithm == 0x0807 &&
          CryptoSpec.ed25519Verify false (asWire publicKey) (asWire message) (asWire signature)
      | none => false }

def config : Config := { h3ClientConfig with x509 := Credential.policy }

def certificate : Certificate := ⟨[], [⟨Credential.leaf.encode, []⟩]⟩

def state0 : State := shared

def state1 : State :=
  commitMessage h3Codec crypto config state0 .client (.clientHello h3Hello) .answerHello

def state2 : State :=
  commitMessage h3Codec crypto config state1 .server (.serverHello serverHello) .encryptedExtensions

def state3 : State :=
  commitMessage h3Codec crypto config state2 .server (.encryptedExtensions h3EE) .serverAuth

def state4 : State :=
  commitMessage h3Codec crypto config state3 .server (.certificate certificate) .serverVerify

def verify : CertificateVerify :=
  ⟨0x0807, crypto.sign 0x0807 (asTls h3SigningSeed) (cvContent crypto state4 .server)⟩

def state5 : State :=
  commitMessage h3Codec crypto config state4 .server (.certificateVerify verify) .serverFinished

def serverFin : Bytes :=
  finished h3Codec crypto state5.hash (finishedBase state5 .server) (authenticationTranscript state5)

def state6 : State :=
  commitMessage h3Codec crypto config state5 .server (.finished serverFin) .clientStart

def clientFin : Bytes :=
  finished h3Codec crypto state6.hash (finishedBase state6 .client) (authenticationTranscript state6)

def state7 : State :=
  commitMessage h3Codec crypto config state6 .client (.finished clientFin) .connected

def changedEE : List Extension :=
  h3EE.map fun ext =>
    if ext.etype = 57 then { ext with data := ext.data.dropLast ++ [8] } else ext

def changed3 : State :=
  commitMessage h3Codec crypto config state2 .server (.encryptedExtensions changedEE) .serverAuth

def changed4 : State :=
  commitMessage h3Codec crypto config changed3 .server (.certificate certificate) .serverVerify

def changedVerify : CertificateVerify :=
  ⟨0x0807, crypto.sign 0x0807 (asTls h3SigningSeed) (cvContent crypto changed4 .server)⟩

def changed5 : State :=
  commitMessage h3Codec crypto config changed4 .server (.certificateVerify changedVerify)
    .serverFinished

end

end TlsEngine.QuicExample.H3.Real
