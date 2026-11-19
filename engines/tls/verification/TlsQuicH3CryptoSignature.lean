import TlsQuicH3CryptoBase

namespace TlsEngine.QuicExample.H3

open HandshakeExample

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def h3SigningSeed : Wire.Bytes := CryptoSpec.ed25519Test1Priv

noncomputable def h3SignatureMessage : Bytes :=
  List.replicate 64 32 ++ text "TLS 1.3, server CertificateVerify" ++ [0] ++
    (withKdf certCrypto).hash .sha256 h3AuthenticationBytes

theorem h3Signing_publicKey :
    CryptoSpec.ed25519PublicKey h3SigningSeed = CryptoSpec.ed25519Test1Pub := by
  decide +kernel

#print axioms h3Signing_publicKey

theorem h3Signing_signature :
    CryptoSpec.ed25519Sign h3SigningSeed (asWire h3SignatureMessage) =
      CryptoSpec.hex ("92ac0cc2f69ac8cc280da540e948fad16761a36ea7ca0fd7826003a1db5a8dd49" ++
        "95416e19f38a5b1a319ccdf39729340d7ffb7592a4419cd12e7abee70c8f00f") := by
  unfold h3SignatureMessage
  rw [h3Authentication_digest]
  decide +kernel

#print axioms h3Signing_signature

end TlsEngine.QuicExample.H3
