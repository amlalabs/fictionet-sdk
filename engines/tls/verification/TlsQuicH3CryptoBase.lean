import TlsQuicH3Example
import CryptoSpec.Hkdf
import CryptoSpec.Ed25519

namespace TlsEngine.QuicExample.H3

open HandshakeExample

def asWire (bs : Tls.Bytes) : Wire.Bytes := bs.map (fun b => Wire.byte b.toNat)

def asTls (bs : Wire.Bytes) : Tls.Bytes := bs.map (fun b => UInt8.ofNat b.val)

def concreteHash : Tls.HashAlg → CryptoSpec.HashFn
  | .sha256 => CryptoSpec.sha256
  | .sha384 => CryptoSpec.sha384

def withKdf (base : Crypto) : Crypto :=
  { base with
    hash := fun h bs => asTls ((concreteHash h).digest (asWire bs))
    hmac := fun h key bs => asTls (CryptoSpec.hmac (concreteHash h) (asWire key) (asWire bs))
    expand := fun h secret info n =>
      asTls (CryptoSpec.hkdfExpand (concreteHash h) (asWire secret) (asWire info) n) }

theorem concreteHash_valid (h : Tls.HashAlg) : (concreteHash h).Valid := by
  cases h
  · exact CryptoSpec.sha256_valid
  · exact CryptoSpec.sha384_valid

theorem concreteHash_length (h : Tls.HashAlg) : (concreteHash h).outLen = h.length := by
  cases h <;> rfl

theorem withKdf_hash_length (base : Crypto) (h : Tls.HashAlg) (bs : Bytes) :
    ((withKdf base).hash h bs).length = h.length := by
  simp only [withKdf, asTls, List.length_map, (concreteHash_valid h).length_digest,
    concreteHash_length]

theorem withKdf_hmac_length (base : Crypto) (h : Tls.HashAlg) (key bs : Bytes) :
    ((withKdf base).hmac h key bs).length = h.length := by
  simp only [withKdf, asTls, List.length_map, CryptoSpec.length_hmac (concreteHash_valid h),
    concreteHash_length]

theorem withKdf_expand_length (base : Crypto) (h : Tls.HashAlg) (secret info : Bytes) (n : Nat) :
    ((withKdf base).expand h secret info n).length = n := by
  simp only [withKdf, asTls, List.length_map,
    CryptoSpec.length_hkdfExpand (concreteHash_valid h)]

theorem withKdf_records (base : Crypto) (services : RecordServicesOk h3Codec base) :
    RecordServicesOk h3Codec (withKdf base) :=
  ⟨services.recordBytes, services.header, withKdf_expand_length base,
    withKdf_hash_length base, withKdf_hmac_length base, services.nonceParameters,
    services.suiteHash⟩

def h3AuthenticationBytes : Bytes :=
  encode (.clientHello h3Hello) ++ encode (.serverHello HandshakeExample.serverHello) ++
    encode (.encryptedExtensions h3EE) ++ encode (.certificate quicCertificate)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h3Authentication_digest :
    (withKdf certCrypto).hash .sha256 h3AuthenticationBytes =
      [0xce, 0x76, 0xd7, 0xf7, 0x16, 0xdd, 0xd4, 0x07,
       0xd0, 0x2a, 0xb6, 0x9c, 0x8a, 0x0f, 0x5d, 0xeb,
       0x97, 0x8c, 0x6f, 0x3c, 0x21, 0x8d, 0xea, 0x23,
       0xde, 0xde, 0x54, 0x1c, 0x17, 0x24, 0x2e, 0x83] := by
  decide +kernel

#print axioms concreteHash_valid
#print axioms concreteHash_length
#print axioms withKdf_hash_length
#print axioms withKdf_hmac_length
#print axioms withKdf_expand_length
#print axioms withKdf_records
#print axioms h3Authentication_digest

end TlsEngine.QuicExample.H3
