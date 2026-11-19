import TlsQuicH3CryptoBase

namespace TlsEngine.QuicExample.H3

open HandshakeExample

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def emptyDigest : Bytes := asTls (CryptoSpec.hex "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")

def earlyValue : Bytes := asTls (CryptoSpec.hex "33ad0a1c607ec03b09e6cd9893680ce210adf300aa1f2660e1b22e10f170f92a")

def earlyDerivedValue : Bytes := asTls (CryptoSpec.hex "6f2615a108c702c5678f54fc9dbab69716c076189c48250cebeac3576c3611ba")

def handshakeValue : Bytes := asTls (CryptoSpec.hex "9a2c1c32b7d49e04c7d06d46438536e5c499401b94d958bb09a7d8e19fa063c6")

def helloDigest : Bytes := asTls (CryptoSpec.hex "36b567389f6f7141c9e7ebe803cc0a991ecb81ddebeb04e9646a80612bfddc1e")

def clientHandshakeValue : Bytes := asTls (CryptoSpec.hex "e6a952f908227c540563829cbaa9ee433d9b3df57215b61d4aba4324bc38e726")

def serverHandshakeValue : Bytes := asTls (CryptoSpec.hex "2275c970afe583a95bdccd68d13792741caa7ba76c753caf6c71d762b1f867e3")

set_option trace.profiler true in
theorem empty_digest (base : Crypto) :
    (withKdf base).hash .sha256 [] = emptyDigest := by
  dsimp only [expandLabel, withKdf]
  decide +kernel

#print axioms empty_digest

set_option trace.profiler true in
theorem early_value (base : Crypto) :
    (withKdf base).hmac .sha256 (zeros .sha256) (zeros .sha256) = earlyValue := by
  dsimp only [expandLabel, withKdf]
  decide +kernel

#print axioms early_value

set_option trace.profiler true in
theorem early_derived_value (base : Crypto) :
    expandLabel h3Codec (withKdf base) .sha256 earlyValue (text "derived") emptyDigest 32 = earlyDerivedValue := by
  dsimp only [expandLabel, withKdf]
  decide +kernel

#print axioms early_derived_value

set_option trace.profiler true in
theorem handshake_value (base : Crypto) :
    (withKdf base).hmac .sha256 earlyDerivedValue (List.replicate 31 0 ++ [1]) = handshakeValue := by
  dsimp only [expandLabel, withKdf]
  decide +kernel

#print axioms handshake_value

set_option trace.profiler true in
theorem hello_digest (base : Crypto) :
    (withKdf base).hash .sha256
      (encode (.clientHello h3Hello) ++ encode (.serverHello serverHello)) = helloDigest := by
  dsimp only [expandLabel, withKdf]
  decide +kernel

#print axioms hello_digest

set_option trace.profiler true in
theorem client_handshake_value (base : Crypto) :
    expandLabel h3Codec (withKdf base) .sha256 handshakeValue (text "c hs traffic") helloDigest 32 = clientHandshakeValue := by
  dsimp only [expandLabel, withKdf]
  decide +kernel

#print axioms client_handshake_value

set_option trace.profiler true in
theorem server_handshake_value (base : Crypto) :
    expandLabel h3Codec (withKdf base) .sha256 handshakeValue (text "s hs traffic") helloDigest 32 = serverHandshakeValue := by
  dsimp only [expandLabel, withKdf]
  decide +kernel

#print axioms server_handshake_value

end TlsEngine.QuicExample.H3

