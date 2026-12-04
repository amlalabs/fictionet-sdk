module
public meta import CryptoSpec
public import CryptoSpec.Tls13
public import CryptoSpec.Quic
public import CryptoSpec.Ssh
public import CryptoSpec.KeyAgreement
public import CryptoSpec.Ed25519
public import CryptoSpec.ChaChaPoly

@[expose] public section

/-! # The RFC examples, evaluated

Every example the RFCs and NIST publications print for a function this
package defines, checked when the file builds (`#guard` evaluates the
definition). After them, inputs the definitions must refuse. The
1,000,000-iteration vectors of RFC 7748 5.2 are not run. -/

namespace CryptoSpec

open Wire

/-! ## SHA (RFC 6234 8.5: TEST1 "abc", TEST2_1, TEST2_2) -/

def test1 : Bytes := ascii "abc"
def test2_1 : Bytes := ascii "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
def test2_2 : Bytes := ascii ("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmn" ++
  "hijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu")

#guard sha1Digest test1 == hex "A9993E364706816ABA3E25717850C26C9CD0D89D"
#guard sha1Digest test2_1 == hex "84983E441C3BD26EBAAE4AA1F95129E5E54670F1"
#guard sha256Digest test1 ==
  hex "BA7816BF8F01CFEA414140DE5DAE2223B00361A396177A9CB410FF61F20015AD"
#guard sha256Digest test2_1 ==
  hex "248D6A61D20638B8E5C026930C3E6039A33CE45964FF2167F6ECEDD419DB06C1"
#guard sha384Digest test1 == hex ("CB00753F45A35E8BB5A03D699AC65007272C32AB0EDED163" ++
  "1A8B605A43FF5BED8086072BA1E7CC2358BAECA134C825A7")
#guard sha384Digest test2_2 == hex ("09330C33F71147E83D192FC782CD1B4753111B173B3B05D2" ++
  "2FA08086E3B0F712FCC7C71A557E2DB966C3E9FA91746039")
#guard sha512Digest test1 == hex ("DDAF35A193617ABACC417349AE20413112E6FA4E89A97EA2" ++
  "0A9EEEE64B55D39A2192992A274FC1A836BA3C23A3FEEBBD454D4423643CE80E2A9AC94FA54CA49F")
#guard sha512Digest test2_2 == hex ("8E959B75DAE313DA8CF4F72814FC143F8F7779C6EB9F7FA1" ++
  "7299AEADB6889018501D289E4900F7E4331B99DEC4B5433AC7D329EEB6DD26545E96E55B874BE909")
-- RFC 8448 3, the "hash" of the empty transcript in "tls13 derived".
#guard sha256Digest [] == hex "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

/-! ## HMAC (RFC 2202 3 for SHA-1; RFC 4231 4 for SHA-256, SHA-384, SHA-512) -/

def hmacKey1 : Bytes := List.replicate 20 (byte 0x0b)
def hmacKey3 : Bytes := List.replicate 20 (byte 0xaa)
def hmacKey4 : Bytes := hex "0102030405060708090a0b0c0d0e0f10111213141516171819"
def hmacKey5 : Bytes := List.replicate 20 (byte 0x0c)
def hmacKey6 : Bytes := List.replicate 131 (byte 0xaa)
def hmacData3 : Bytes := List.replicate 50 (byte 0xdd)
def hmacData4 : Bytes := List.replicate 50 (byte 0xcd)
def hmacData7 : Bytes := ascii ("This is a test using a larger than block-size key and a larger " ++
  "than block-size data. The key needs to be hashed before being used by the HMAC algorithm.")

#guard hmac sha1 hmacKey1 (ascii "Hi There") == hex "b617318655057264e28bc0b6fb378c8ef146be00"
#guard hmac sha1 (ascii "Jefe") (ascii "what do ya want for nothing?") ==
  hex "effcdf6ae5eb2fa2d27416d5f184df9c259a7c79"
#guard hmac sha1 hmacKey3 hmacData3 == hex "125d7342b9ac11cd91a39af48aa17b4f63f175d3"
#guard hmac sha1 hmacKey4 hmacData4 == hex "4c9007f4026250c6bc8414f9bf50c86c2d7235da"
#guard hmacTrunc sha1 12 hmacKey5 (ascii "Test With Truncation") == hex "4c1a03424b55e07fe7f27be1"
#guard hmac sha1 (List.replicate 80 (byte 0xaa))
    (ascii "Test Using Larger Than Block-Size Key - Hash Key First") ==
  hex "aa4ae5e15272d00e95705637ce8a3b55ed402112"
#guard hmac sha1 (List.replicate 80 (byte 0xaa))
    (ascii "Test Using Larger Than Block-Size Key and Larger Than One Block-Size Data") ==
  hex "e8e99d0f45237d786d6bbaa7965c7808bbff1a91"

-- RFC 4231 4.2, test case 1.
#guard hmac sha256 hmacKey1 (ascii "Hi There") ==
  hex "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"
#guard hmac sha384 hmacKey1 (ascii "Hi There") == hex ("afd03944d84895626b0825f4ab46907f" ++
  "15f9dadbe4101ec682aa034c7cebc59cfaea9ea9076ede7f4af152e8b2fa9cb6")
#guard hmac sha512 hmacKey1 (ascii "Hi There") == hex ("87aa7cdea5ef619d4ff0b4241a1d6cb0" ++
  "2379f4e2ce4ec2787ad0b30545e17cdedaa833b7d6b8a702038b274eaea3f4e4" ++
  "be9d914eeb61f1702e696c203a126854")
-- 4.3, test case 2: a key shorter than the output.
#guard hmac sha256 (ascii "Jefe") (ascii "what do ya want for nothing?") ==
  hex "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"
#guard hmac sha384 (ascii "Jefe") (ascii "what do ya want for nothing?") ==
  hex ("af45d2e376484031617f78d2b58a6b1b9c7ef464f5a01b47e42ec3736322445e" ++
    "8e2240ca5e69e2c78b3239ecfab21649")
#guard hmac sha512 (ascii "Jefe") (ascii "what do ya want for nothing?") ==
  hex ("164b7a7bfcf819e2e395fbe73b56e0a387bd64222e831fd610270cd7ea250554" ++
    "9758bf75c05a994a6d034f65f8f0e6fdcaeab1a34d4a6b4b636e070a38bce737")
-- 4.4 and 4.5, test cases 3 and 4.
#guard hmac sha256 hmacKey3 hmacData3 ==
  hex "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe"
#guard hmac sha256 hmacKey4 hmacData4 ==
  hex "82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b"
#guard hmac sha512 hmacKey4 hmacData4 ==
  hex ("b0ba465637458c6990e5a8c5f61d4af7e576d97ff94b872de76f8050361ee3db" ++
    "a91ca5c11aa25eb4d679275cc5788063a5f19741120c4f2de2adebeb10a298dd")
-- 4.6, test case 5: output truncated to 128 bits.
#guard hmacTrunc sha256 16 hmacKey5 (ascii "Test With Truncation") ==
  hex "a3b6167473100ee06e0c796c2955552b"
#guard hmacTrunc sha384 16 hmacKey5 (ascii "Test With Truncation") ==
  hex "3abf34c3503b2a23a46efc619baef897"
-- 4.7, test case 6: a key longer than the block, hashed first.
#guard hmac sha256 hmacKey6 (ascii "Test Using Larger Than Block-Size Key - Hash Key First") ==
  hex "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54"
#guard hmac sha384 hmacKey6 (ascii "Test Using Larger Than Block-Size Key - Hash Key First") ==
  hex ("4ece084485813e9088d2c63a041bc5b44f9ef1012a2b588f3cd11f05033ac4c6" ++
    "0c2ef6ab4030fe8296248df163f44952")
-- 4.8, test case 7: key and data longer than the block.
#guard hmac sha256 hmacKey6 hmacData7 ==
  hex "9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2"
#guard hmac sha384 hmacKey6 hmacData7 ==
  hex ("6617178e941f020d351e2f254e8fd32c602420feb0b8fb9adccebb82461e99c5" ++
    "a678cc31e799176d3860e6110c46523e")

/-! ## HKDF (RFC 5869 Appendix A) -/

def hkdfIkm80 : Bytes := (List.range 80).map byte
def hkdfSalt80 : Bytes := (List.range 80).map fun i => byte (0x60 + i)
def hkdfInfo80 : Bytes := (List.range 80).map fun i => byte (0xb0 + i)

-- A.1, test case 1.
#guard hkdfExtract sha256 (some (hex "000102030405060708090a0b0c")) (List.replicate 22 (byte 0x0b)) ==
  hex "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5"
#guard hkdfExpand sha256 (hex "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5")
    (hex "f0f1f2f3f4f5f6f7f8f9") 42 ==
  hex "3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865"
-- A.2, test case 2: longer inputs and outputs.
#guard hkdfExtract sha256 (some hkdfSalt80) hkdfIkm80 ==
  hex "06a6b88c5853361a06104c9ceb35b45cef760014904671014a193f40c15fc244"
#guard hkdfExpand sha256 (hex "06a6b88c5853361a06104c9ceb35b45cef760014904671014a193f40c15fc244")
    hkdfInfo80 82 ==
  hex ("b11e398dc80327a1c8e7f78c596a49344f012eda2d4efad8a050cc4c19afa97c" ++
    "59045a99cac7827271cb41c65e590e09da3275600c2f09b8367793a9aca3db71" ++
    "cc30c58179ec3e87c14c01d5c1f3434f1d87")
-- A.3, test case 3: empty salt and info.
#guard hkdfExtract sha256 (some []) (List.replicate 22 (byte 0x0b)) ==
  hex "19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04"
#guard hkdfExpand sha256 (hex "19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04")
    [] 42 ==
  hex "8da4e775a563c18f715f802a063c5a31b8a11f5c5ee1879ec3454e5f3c738d2d9d201395faa4b61a96c8"
-- A.4 to A.7, SHA-1.
#guard hkdfExtract sha1 (some (hex "000102030405060708090a0b0c")) (List.replicate 11 (byte 0x0b)) ==
  hex "9b6c18c432a7bf8f0e71c8eb88f4b30baa2ba243"
#guard hkdfExpand sha1 (hex "9b6c18c432a7bf8f0e71c8eb88f4b30baa2ba243") (hex "f0f1f2f3f4f5f6f7f8f9")
    42 ==
  hex "085a01ea1b10f36933068b56efa5ad81a4f14b822f5b091568a9cdd4f155fda2c22e422478d305f3f896"
#guard hkdfExtract sha1 (some hkdfSalt80) hkdfIkm80 == hex "8adae09a2a307059478d309b26c4115a224cfaf6"
#guard hkdfExpand sha1 (hex "8adae09a2a307059478d309b26c4115a224cfaf6") hkdfInfo80 82 ==
  hex ("0bd770a74d1160f7c9f12cd5912a06ebff6adcae899d92191fe4305673ba2ffe" ++
    "8fa3f1a4e5ad79f3f334b3b202b2173c486ea37ce3d397ed034c7f9dfeb15c5e" ++
    "927336d0441f4c4300e2cff0d0900b52d3b4")
#guard hkdfExtract sha1 (some []) (List.replicate 22 (byte 0x0b)) ==
  hex "da8c8a73c7fa77288ec6f5e7c297786aa0d32d01"
#guard hkdfExpand sha1 (hex "da8c8a73c7fa77288ec6f5e7c297786aa0d32d01") [] 42 ==
  hex "0ac1af7002b3d761d1e55298da9d0506b9ae52057220a306e07b6b87e8df21d0ea00033de03984d34918"
-- A.7: salt not provided.
#guard hkdfExtract sha1 none (List.replicate 22 (byte 0x0c)) ==
  hex "2adccada18779e7c2077ad2eb19d3f3e731385dd"
#guard hkdfExpand sha1 (hex "2adccada18779e7c2077ad2eb19d3f3e731385dd") [] 42 ==
  hex "2c91117204d745f3500d636a62f64f0ab3bae548aa53d423b0d1f27ebba6f5e5673a081d70cce7acfc48"

/-! ## TLS 1.3 key schedule (RFC 8448 section 3, Simple 1-RTT Handshake) -/

#guard tls13Prefix == ascii "tls13 "

def rfc8448ClientHello : Bytes := hex ("010000c00303cb34ecb1e78163ba1c38c6dacb196a6dffa21a8d9912ec18a2ef6283" ++
  "024dece7000006130113031302010000910000000b0009000006736572766572ff01000100000a00140012001d" ++
  "0017001800190100010101020103010400230000003300260024001d002099381de560e4bd43d23d8e435a7d" ++
  "bafeb3c06e51c13cae4d5413691e529aaf2c002b0003020304000d0020001e040305030603020308040805" ++
  "080604010501060102010402050206020202002d00020101001c00024001")

def rfc8448ServerHello : Bytes := hex ("020000560303a6af06a4121860dc5e6e60249cd34c95930c8ac5cb1434dac155772e" ++
  "d3e2692800130100002e00330024001d0020c9828876112095fe66762bdbf7c672e156d6cc253b833df1dd69" ++
  "b1b04e751f0f002b00020304")

def rfc8448Shared : Bytes := hex "8bd4054fb55b9d63fdfbacf9f04b9f0d35e6d63f537563efd46272900f89492d"

#guard rfc8448ClientHello.length == 196
#guard rfc8448ServerHello.length == 90
#guard earlySecret sha256 none ==
  hex "33ad0a1c607ec03b09e6cd9893680ce210adf300aa1f2660e1b22e10f170f92a"
#guard hkdfLabel (ascii "derived") (sha256Digest []) 32 ==
  hex ("00200d746c733133206465726976656420e3b0c44298fc1c149afbf4c8996fb924" ++
    "27ae41e4649b934ca495991b7852b855")
#guard derivedSalt sha256 (earlySecret sha256 none) ==
  hex "6f2615a108c702c5678f54fc9dbab69716c076189c48250cebeac3576c3611ba"
#guard handshakeSecret sha256 (earlySecret sha256 none) (some rfc8448Shared) ==
  hex "1dc826e93606aa6fdc0aadc12f741b01046aa6b99f691ed221a9f0ca043fbeac"
#guard sha256Digest (rfc8448ClientHello ++ rfc8448ServerHello) ==
  hex "860c06edc07858ee8e78f0e7428c58edd6b43f2ca3e6e95f02ed063cf0e1cad8"
#guard scheduleSecret sha256 (hex "1dc826e93606aa6fdc0aadc12f741b01046aa6b99f691ed221a9f0ca043fbeac")
    .clientHandshakeTraffic (sha256Digest (rfc8448ClientHello ++ rfc8448ServerHello)) ==
  hex "b3eddb126e067f35a780b3abf45e2d8f3b1a950738f52e9600746a0e27a55a21"
#guard scheduleSecret sha256 (hex "1dc826e93606aa6fdc0aadc12f741b01046aa6b99f691ed221a9f0ca043fbeac")
    .serverHandshakeTraffic (sha256Digest (rfc8448ClientHello ++ rfc8448ServerHello)) ==
  hex "b67b7d690cc16c4e75e54213cb2d37b4e9c912bcded9105d42befd59d391ad38"
#guard derivedSalt sha256 (hex "1dc826e93606aa6fdc0aadc12f741b01046aa6b99f691ed221a9f0ca043fbeac") ==
  hex "43de77e0c77713859a944db9db2590b53190a65b3ee2e4f12dd7a0bb7ce254b4"
#guard masterSecret sha256 (hex "1dc826e93606aa6fdc0aadc12f741b01046aa6b99f691ed221a9f0ca043fbeac") ==
  hex "18df06843d13a08bf2a449844c5f8a478001bc4d4c627984d5a41da8d0402919"
#guard hkdfLabel (ascii "key") [] 16 == hex "001009746c733133206b657900"
#guard hkdfLabel (ascii "iv") [] 12 == hex "000c08746c73313320697600"
#guard trafficKey sha256 (hex "b67b7d690cc16c4e75e54213cb2d37b4e9c912bcded9105d42befd59d391ad38") 16 ==
  hex "3fce516009c21727d0f2e4e86ee403bc"
#guard trafficIv sha256 (hex "b67b7d690cc16c4e75e54213cb2d37b4e9c912bcded9105d42befd59d391ad38") 12 ==
  hex "5d313eb2671276ee13000b30"
#guard finishedKey sha256 (hex "b67b7d690cc16c4e75e54213cb2d37b4e9c912bcded9105d42befd59d391ad38") ==
  hex "008d3b66f816ea559f96b537e885c31fc068bf492c652f01f288a1d8cdc19fc8"
-- The X25519 key exchange of the same handshake.
#guard x25519 (hex "49af42ba7f7994852d713ef2784bcbcaa7911de26adc5642cb634540e7ea5005") x25519Base ==
  hex "99381de560e4bd43d23d8e435a7dbafeb3c06e51c13cae4d5413691e529aaf2c"
#guard x25519 (hex "b1580eeadf6dd589b8ef4f2d5652578cc810e9980191ec8d058308cea216a21e") x25519Base ==
  hex "c9828876112095fe66762bdbf7c672e156d6cc253b833df1dd69b1b04e751f0f"
#guard x25519 (hex "b1580eeadf6dd589b8ef4f2d5652578cc810e9980191ec8d058308cea216a21e")
    (hex "99381de560e4bd43d23d8e435a7dbafeb3c06e51c13cae4d5413691e529aaf2c") == rfc8448Shared

/-! ## QUIC (RFC 9001 Appendix A.1, A.4, A.5; 5.8) -/

def rfc9001Dcid : Bytes := hex "8394c8f03e515708"

#guard hkdfLabel (ascii "client in") [] 32 == hex "00200f746c73313320636c69656e7420696e00"
#guard hkdfLabel (ascii "server in") [] 32 == hex "00200f746c7331332073657276657220696e00"
#guard hkdfLabel (ascii "quic key") [] 16 == hex "00100e746c7331332071756963206b657900"
#guard hkdfLabel (ascii "quic iv") [] 12 == hex "000c0d746c733133207175696320697600"
#guard hkdfLabel (ascii "quic hp") [] 16 == hex "00100d746c733133207175696320687000"
#guard initialAead == .aes128Gcm
#guard initialHp == .aes128
#guard initialAead.hpAlg == some initialHp
#guard ChaCha20.CounterOk (2 ^ 32 - 1) 0
#guard ChaCha20.CounterOk (2 ^ 32 - 1) 1
#guard ChaCha20.CounterOk (2 ^ 32 - 1) 64
#guard ¬ ChaCha20.CounterOk (2 ^ 32 - 1) 65
#guard ¬ ChaCha20.CounterOk (2 ^ 32) 0
#guard initialSecret .v1 rfc9001Dcid ==
  hex "7db5df06e7a69e432496adedb00851923595221596ae2ae9fb8115c1e9ed0a44"
#guard clientInitialSecret .v1 rfc9001Dcid ==
  hex "c00cf151ca5be075ed0ebfb5c80323c42d6b7db67881289af4008f1f6c357aea"
#guard initialKey .v1 (clientInitialSecret .v1 rfc9001Dcid) == hex "1f369613dd76d5467730efcbe3b1a22d"
#guard initialIv .v1 (clientInitialSecret .v1 rfc9001Dcid) ==
  hex "fa044b2f42a3fd3b46fb255c"
#guard initialHpKey .v1 (clientInitialSecret .v1 rfc9001Dcid) ==
  hex "9f50449e04a0e810283a1e9933adedd2"
#guard serverInitialSecret .v1 rfc9001Dcid ==
  hex "3c199828fd139efd216c155ad844cc81fb82fa8d7446fa7d78be803acdda951b"
#guard initialKey .v1 (serverInitialSecret .v1 rfc9001Dcid) == hex "cf3a5331653c364c88f0f379b6067e37"
#guard initialIv .v1 (serverInitialSecret .v1 rfc9001Dcid) ==
  hex "0ac1493ca1905853b0bba03e"
#guard initialHpKey .v1 (serverInitialSecret .v1 rfc9001Dcid) ==
  hex "c206b8d9b9f0f37644430b490eeaa314"
-- 5.8: the Retry key and nonce are the "quic key" and "quic iv" of the retry secret.
#guard quicKey sha256 .v1 (retrySecret .v1) 16 == retryKey .v1
#guard quicIv sha256 .v1 (retrySecret .v1) (AeadAlg.aes128Gcm.params) == retryNonce .v1

def rfc9001A5Secret : Bytes :=
  hex "9ac312a7f877468ebe69422748ad00a15443f18203a07d6060f688f30f21632b"

#guard quicKey sha256 .v1 rfc9001A5Secret 32 ==
  hex "c6d98ff3441c3fe1b2182094f69caa2ed4b716b65488960a7a984979fb23e1c8"
#guard quicIv sha256 .v1 rfc9001A5Secret (AeadAlg.chacha20Poly1305.params) ==
  hex "e0459b3474bdd0e44a41c144"
#guard quicHp sha256 .v1 rfc9001A5Secret HpAlg.chacha20.keyLen ==
  hex "25a282b9e82f06f21f488917a4fc8f1b73573685608597d0efcb076b0ab7a7a4"
#guard quicNextSecret sha256 .v1 rfc9001A5Secret ==
  hex "1223504755036d556342ee9361d253421a826c9ecdf3c7148684b36b714881f9"
-- A.5: the nonce of packet number 654360564.
#guard xorNonce (hex "e0459b3474bdd0e44a41c144") 654360564 == hex "e0459b3474bdd0e46d417eb0"

/-! ## QUIC version 2 (RFC 9369 Appendix A.1; 3.3.3) -/

#guard hkdfLabel QuicVersion.v2.keyLabel [] 16 == hex "001010746c73313320717569637632206b657900"
#guard hkdfLabel QuicVersion.v2.ivLabel [] 12 == hex "000c0f746c7331332071756963763220697600"
#guard hkdfLabel QuicVersion.v2.hpLabel [] 16 == hex "00100f746c7331332071756963763220687000"
#guard initialSecret .v2 rfc9001Dcid ==
  hex "2062e8b3cd8d52092614b8071d0aa1fb7c2e3ac193f78b280e72d8f5751f6aba"
#guard clientInitialSecret .v2 rfc9001Dcid ==
  hex "14ec9d6eb9fd7af83bf5a668bc17a7e283766aade7ecd0891f70f9ff7f4bf47b"
#guard initialKey .v2 (clientInitialSecret .v2 rfc9001Dcid) ==
  hex "8b1a0bc121284290a29e0971b5cd045d"
#guard initialIv .v2 (clientInitialSecret .v2 rfc9001Dcid) ==
  hex "91f73e2351d8fa91660e909f"
#guard initialHpKey .v2 (clientInitialSecret .v2 rfc9001Dcid) ==
  hex "45b95e15235d6f45a6b19cbcb0294ba9"
#guard serverInitialSecret .v2 rfc9001Dcid ==
  hex "0263db1782731bf4588e7e4d93b7463907cb8cd8200b5da55a8bd488eafc37c1"
#guard initialKey .v2 (serverInitialSecret .v2 rfc9001Dcid) ==
  hex "82db637861d55e1d011f19ea71d5d2a7"
#guard initialIv .v2 (serverInitialSecret .v2 rfc9001Dcid) ==
  hex "dd13c276499c0249d3310652"
#guard initialHpKey .v2 (serverInitialSecret .v2 rfc9001Dcid) ==
  hex "edf6d05c83121201b436e16877593c3a"
#guard quicKey sha256 .v2 (retrySecret .v2) 16 == retryKey .v2
#guard quicIv sha256 .v2 (retrySecret .v2) (AeadAlg.aes128Gcm.params) == retryNonce .v2

/-! ## X25519 and X448 (RFC 7748 5.2, 6.1, 6.2) -/

#guard x25519 (hex "a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4")
    (hex "e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c") ==
  hex "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552"
#guard x25519 (hex "4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d")
    (hex "e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493") ==
  hex "95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957"
#guard x448 (hex ("3d262fddf9ec8e88495266fea19a34d28882acef045104d0d1aae121" ++
      "700a779c984c24f8cdd78fbff44943eba368f54b29259a4f1c600ad3"))
    (hex ("06fce640fa3487bfda5f6cf2d5263f8aad88334cbd07437f020f08f9" ++
      "814dc031ddbdc38c19c6da2583fa5429db94ada18aa7a7fb4ef8a086")) ==
  hex ("ce3e4ff95a60dc6697da1db1d85e6afbdf79b50a2412d7546d5f239f" ++
    "e14fbaadeb445fc66a01b0779d98223961111e21766282f73dd96b6f")
#guard x448 (hex ("203d494428b8399352665ddca42f9de8fef600908e0d461cb021f8c5" ++
      "38345dd77c3e4806e25f46d3315c44e0a5b4371282dd2c8d5be3095f"))
    (hex ("0fbcc2f993cd56d3305b0b7d9e55d4c1a8fb5dbb52f8e9a1e9b6201b" ++
      "165d015894e56c4d3570bee52fe205e28a78b91cdfbde71ce8d157db")) ==
  hex ("884a02576239ff7a2f2f63b2db6a9ff37047ac13568e1e30fe63c4a7" ++
    "ad1b3ee3a5700df34321d62077e63633c575c1c954514e99da7c179d")

/-- RFC 7748 5.2: "For each iteration, set k to be the result of calling the
function and u to be the old value of k." -/
def iterate (f : Bytes → Bytes → Bytes) : Nat → Bytes → Bytes → Bytes
  | 0, k, _ => k
  | n + 1, k, u => iterate f n (f k u) k

#guard iterate x25519 1 x25519Base x25519Base ==
  hex "422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079"
#guard iterate x25519 1000 x25519Base x25519Base ==
  hex "684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51"
#guard iterate x448 1 x448Base x448Base ==
  hex ("3f482c8a9f19b01e6c46ee9711d9dc14fd4bf67af30765c2ae2b846a" ++
    "4d23a8cd0db897086239492caf350b51f833868b9bc2b3bca9cf4113")
#guard iterate x448 1000 x448Base x448Base ==
  hex ("aa3b4749d55b9daf1e5b00288826c467274ce3ebbdd5c17b975e09d4" ++
    "af6c67cf10d087202db88286e2b79fceea3ec353ef54faa26e219f38")

-- 6.1: Alice and Bob.
def alice25519 : Bytes := hex "77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a"
def bob25519 : Bytes := hex "5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb"
#guard x25519 alice25519 x25519Base ==
  hex "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a"
#guard x25519 bob25519 x25519Base ==
  hex "de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f"
#guard (x25519Group true).agree alice25519 (x25519 bob25519 x25519Base) ==
  some (hex "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742")
#guard (x25519Group true).agree bob25519 (x25519 alice25519 x25519Base) ==
  some (hex "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742")

-- 6.2: Alice and Bob on X448.
def alice448 : Bytes := hex ("9a8f4925d1519f5775cf46b04b5800d4ee9ee8bae8bc5565d498c28d" ++
  "d9c9baf574a9419744897391006382a6f127ab1d9ac2d8c0a598726b")
def bob448 : Bytes := hex ("1c306a7ac2a0e2e0990b294470cba339e6453772b075811d8fad0d1d" ++
  "6927c120bb5ee8972b0d3e21374c9c921b09d1b0366f10b65173992d")
#guard x448 alice448 x448Base == hex ("9b08f7cc31b7e3e67d22d5aea121074a273bd2b83de09c63faa73d2c" ++
  "22c5d9bbc836647241d953d40c5b12da88120d53177f80e532c41fa0")
#guard x448 bob448 x448Base == hex ("3eb7a829b0cd20f5bcfc0b599b6feccf6da4627107bdb0d4f345b430" ++
  "27d8b972fc3e34fb4232a13ca706dcb57aec3dae07bdc1c67bf33609")
#guard (x448Group true).agree alice448 (x448 bob448 x448Base) ==
  some (hex ("07fff4181ac6cc95ec1c16a94a0f74d12da232ce40a77552281d282b" ++
    "b60c0b56fd2464c335543936521c24403085d59a449a5037514a879d"))


/-! ## AES (FIPS 197 5.1.1 example, Appendix C.1 and C.3) -/

#guard subByte 0x53 == 0xed
#guard subByte 0x00 == 0x63
#guard aesCipher (hex "000102030405060708090a0b0c0d0e0f") (hex "00112233445566778899aabbccddeeff") ==
  hex "69c4e0d86a7b0430d8cdb78070b4c55a"
#guard aesCipher (hex "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f")
    (hex "00112233445566778899aabbccddeeff") ==
  hex "8ea2b7ca516745bfeafc49904b496089"

/-! ## AES-GCM (the GCM specification's test cases, McGrew and Viega, with
the 96-bit IV RFC 5116 5.1 and 5.2 fix) -/

def gcmKey15 : Bytes := hex "feffe9928665731c6d6a8f9467308308"
def gcmIv15 : Bytes := hex "cafebabefacedbaddecaf888"
def gcmPlain16 : Bytes := hex ("d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72" ++
  "1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39")
def gcmAad16 : Bytes := hex "feedfacedeadbeeffeedfacedeadbeefabaddad2"

-- Test case 2: AES-128, one zero block.
#guard aes128GcmRef.encrypt (zeros 16) (zeros 12) (zeros 16) [] ==
  some (hex "0388dace60b6a392f328c2b971b2fe78ab6e47d42cec13bdf53a67b21257bddf")
-- Test case 4: AES-128 with associated data and a partial last block.
#guard aes128GcmRef.encrypt gcmKey15 gcmIv15 gcmPlain16 gcmAad16 ==
  some (hex ("42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e" ++
    "21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091" ++ "5bc94fbc3221a5db94fae95ae7121a47"))
-- Test case 13: AES-256, empty plaintext.
#guard aes256GcmRef.encrypt (zeros 32) (zeros 12) [] [] == some (hex "530f8afbc74536b9a963b4f1c4cb738b")
-- Test case 14: AES-256, one zero block.
#guard aes256GcmRef.encrypt (zeros 32) (zeros 12) (zeros 16) [] ==
  some (hex "cea7403d4d606b6e074ec5d3baf39d18d0d1c8a799996bf0265b98b5d48ab919")
-- Test case 15: AES-256, four blocks.
#guard aes256GcmRef.encrypt (gcmKey15 ++ gcmKey15) gcmIv15 (gcmPlain16 ++ hex "1aafd255") [] ==
  some (hex ("522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa" ++
    "8cb08e48590dbb3da7b08b1056828838c5f61e6393ba7a0abcc9f662898015ad" ++
    "b094dac5d93471bdec1a502270e3cc6c"))
-- Test case 16: AES-256 with associated data and a partial last block.
def gcmCipher16 : Bytes := hex ("522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa" ++
  "8cb08e48590dbb3da7b08b1056828838c5f61e6393ba7a0abcc9f662" ++ "76fc6ece0f4e1768cddf8853bb2d551b")
#guard aes256GcmRef.encrypt (gcmKey15 ++ gcmKey15) gcmIv15 gcmPlain16 gcmAad16 == some gcmCipher16
#guard aes256GcmRef.decrypt (gcmKey15 ++ gcmKey15) gcmIv15 gcmCipher16 gcmAad16 == some gcmPlain16
-- RFC 5116 2.2: a changed tag, ciphertext or associated data is FAIL.
#guard aes256GcmRef.decrypt (gcmKey15 ++ gcmKey15) gcmIv15 (gcmCipher16.dropLast ++ [byte 0x1a]) gcmAad16 ==
  none
#guard aes256GcmRef.decrypt (gcmKey15 ++ gcmKey15) gcmIv15 (byte 0x53 :: gcmCipher16.tail) gcmAad16 == none
#guard aes256GcmRef.decrypt (gcmKey15 ++ gcmKey15) gcmIv15 gcmCipher16 gcmAad16.tail == none

-- RFC 9001 A.4 and RFC 9369 A.4: the Retry Integrity Tags, AEAD_AES_128_GCM of
-- the empty plaintext with the Retry Pseudo-Packet as associated data.
#guard aes128GcmRef.encrypt (retryKey .v1) (retryNonce .v1) []
    (hex "088394c8f03e515708ff000000010008f067a5502a4262b5746f6b656e") ==
  some (hex "04a265ba2eff4d829058fb3f0f2496ba")
#guard aes128GcmRef.encrypt (retryKey .v2) (retryNonce .v2) []
    (hex "088394c8f03e515708cf6b3343cf0008f067a5502a4262b5746f6b656e") ==
  some (hex "c8646ce8bfe33952d955543665dcc7b6")
-- RFC 9001 A.2: the AES header protection mask of the client Initial.
#guard hpMask aes128 aes256 chacha20 initialHp (initialHpKey .v1 (clientInitialSecret .v1 rfc9001Dcid))
    (hex "d1b1c98dd7689fb8ec11d242b123dc9b") == hex "437b9aec36"

/-! ## AES-CCM (RFC 3610 8; NIST SP 800-38C Appendix C) -/

-- RFC 3610 packet vector 1: M = 8, L = 2, 8 octets of header as associated data.
#guard ccmSeal aes128 8 (hex "c0c1c2c3c4c5c6c7c8c9cacbcccdcecf") (hex "00000003020100a0a1a2a3a4a5")
    (hex "08090a0b0c0d0e0f101112131415161718191a1b1c1d1e") (hex "0001020304050607") ==
  hex "588c979a61c663d2f066d0c2c0f989806d5f6b61dac38417e8d12cfdf926e0"
-- RFC 3610 packet vector 7: M = 10.
#guard ccmSeal aes128 10 (hex "c0c1c2c3c4c5c6c7c8c9cacbcccdcecf") (hex "00000009080706a0a1a2a3a4a5")
    (hex "08090a0b0c0d0e0f101112131415161718191a1b1c1d1e") (hex "0001020304050607") ==
  hex "0135d1b2c95f41d5d1d4fec185d166b8094e999dfed96c048c56602c97acbb7490"
-- SP 800-38C C.1 (Tlen = 32, Nlen = 56) and C.2 (Tlen = 48, Nlen = 64).
#guard ccmSeal aes128 4 (hex "404142434445464748494a4b4c4d4e4f") (hex "10111213141516")
    (hex "20212223") (hex "0001020304050607") == hex "7162015b4dac255d"
#guard ccmSeal aes128 6 (hex "404142434445464748494a4b4c4d4e4f") (hex "1011121314151617")
    (hex "202122232425262728292a2b2c2d2e2f") (hex "000102030405060708090a0b0c0d0e0f") ==
  hex "d2a1f0e051ea5f62081a7792073d593d1fc64fbfaccd"
-- SP 800-38C C.3 (Tlen = 64, Nlen = 96): the parameters of AEAD_AES_128_CCM_8.
def ccmKey : Bytes := hex "404142434445464748494a4b4c4d4e4f"
def ccmNonce3 : Bytes := hex "101112131415161718191a1b"
def ccmAad3 : Bytes := hex "000102030405060708090a0b0c0d0e0f10111213"
def ccmPlain3 : Bytes := hex "202122232425262728292a2b2c2d2e2f3031323334353637"
def ccmCipher3 : Bytes := hex "e3b201a9f5b71a7a9b1ceaeccd97e70b6176aad9a4428aa5484392fbc1b09951"
#guard aes128Ccm8Ref.encrypt ccmKey ccmNonce3 ccmPlain3 ccmAad3 == some ccmCipher3
#guard aes128Ccm8Ref.decrypt ccmKey ccmNonce3 ccmCipher3 ccmAad3 == some ccmPlain3
#guard aes128Ccm8Ref.decrypt ccmKey ccmNonce3 (ccmCipher3.dropLast ++ [byte 0x50]) ccmAad3 == none
-- AEAD_AES_128_CCM is the same construction with M = 16 (RFC 5116 5.3): the
-- encrypted message is the same (the counter blocks do not depend on M) and
-- the tag has 16 octets.
#guard (aes128CcmRef.encrypt ccmKey ccmNonce3 ccmPlain3 ccmAad3).map (·.take 24) == some (ccmCipher3.take 24)
#guard (aes128CcmRef.encrypt ccmKey ccmNonce3 ccmPlain3 ccmAad3).map (·.length) == some (24 + 16)

/-! ## ChaCha20 and Poly1305 (RFC 8439 2.3.2, 2.5.2, 2.6.2, 2.8.2) -/

#guard chachaBlock (hex "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f") 1
    (hex "000000090000004a00000000") ==
  hex ("10f1e7e4d13b5915500fdd1fa32071c4c7d1f4c733c068030422aa9ac3d46c4e" ++
    "d2826446079faa0914c2d705d98b02a2b5129cd1de164eb9cbd083e8a2503c4e")
#guard poly1305 (hex "85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b")
    (ascii "Cryptographic Forum Research Group") == hex "a8061dc1305136c6c22b8baf0c0127a9"
#guard poly1305KeyGen (hex "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f")
    (hex "000000000001020304050607") ==
  hex "8ad5a08b905f81cc815040274ab29471a833b637e3fd0da508dbb8e2fdd1a646"

def chachaPolyExampleKey : Bytes :=
  hex "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f"
def chachaPolyExampleNonce : Bytes := hex "070000004041424344454647"
def chachaPolyExampleAad : Bytes := hex "50515253c0c1c2c3c4c5c6c7"
def chachaPolyExamplePlaintext : Bytes := ascii ("Ladies and Gentlemen of the class of '99: " ++
  "If I could offer you only one tip for the future, sunscreen would be it.")
def chachaPolyExampleCiphertext : Bytes :=
  hex ("d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d6" ++
    "3dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b3692ddbd7f2d778b8c9803aee328091b58" ++
    "fab324e4fad675945585808b4831d7bc3ff4def08e4b7a9de576d26586cec64b6116" ++
    "1ae10b594f09e26a7e902ecbd0600691")
#guard chacha20Poly1305Ref.encrypt chachaPolyExampleKey chachaPolyExampleNonce chachaPolyExamplePlaintext
    chachaPolyExampleAad == some chachaPolyExampleCiphertext
#guard chacha20Poly1305Ref.decrypt chachaPolyExampleKey chachaPolyExampleNonce chachaPolyExampleCiphertext
    chachaPolyExampleAad == some chachaPolyExamplePlaintext
#guard chacha20Poly1305Ref.decrypt chachaPolyExampleKey chachaPolyExampleNonce chachaPolyExampleCiphertext
    chachaPolyExampleAad.tail == none
-- RFC 9001 A.5: the protected payload of the short header packet, and the
-- ChaCha20 header protection mask.
#guard chacha20Poly1305Ref.encrypt (hex "c6d98ff3441c3fe1b2182094f69caa2ed4b716b65488960a7a984979fb23e1c8")
    (hex "e0459b3474bdd0e46d417eb0") (hex "01") (hex "4200bff4") ==
  some (hex "655e5cd55c41f69080575d7999c25a5bfb")
#guard hpMask aes128 aes256 chacha20 .chacha20
    (hex "25a282b9e82f06f21f488917a4fc8f1b73573685608597d0efcb076b0ab7a7a4")
    (hex "5e5cd55c41f69080575d7999c25a5bfb") == hex "aefefe7d03"

/-! ## Ed25519 (RFC 8032 7.1, TEST 1 to TEST 3) -/

#guard ed25519PublicKey ed25519Test1Priv == ed25519Test1Pub
#guard ed25519Sign ed25519Test1Priv [] == ed25519Test1Sig
#guard ed25519PublicKey ed25519Test2Priv == ed25519Test2Pub
#guard ed25519Sign ed25519Test2Priv ed25519Test2Msg == ed25519Test2Sig
#guard ed25519PublicKey ed25519Test3Priv == ed25519Test3Pub
#guard ed25519Sign ed25519Test3Priv ed25519Test3Msg == ed25519Test3Sig
#guard [true, false].all fun c =>
  ed25519Verify c ed25519Test1Pub [] ed25519Test1Sig &&
  ed25519Verify c ed25519Test2Pub ed25519Test2Msg ed25519Test2Sig &&
  ed25519Verify c ed25519Test3Pub ed25519Test3Msg ed25519Test3Sig
-- RFC 8032 5.1.7: a flipped bit, a changed message, and S + L are refused,
-- with either group equation.
#guard [true, false].all fun c =>
  !ed25519Verify c ed25519Test1Pub [] ed25519Test1SigFlipped &&
  !ed25519Verify c ed25519Test2Pub ed25519Test2MsgChanged ed25519Test2Sig &&
  !ed25519Verify c ed25519Test1Pub [] ed25519Test1SigSPlusL
-- S + L satisfies the group equation: only the range check of step 1 refuses it.
#guard edEq (edMul 256 (leNat (ed25519Test1SigSPlusL.drop 32)) edBase)
  (edMul 256 (leNat (ed25519Test1Sig.drop 32)) edBase)
-- A signature under another key, and a public key that does not decode
-- (y = p), are refused.
#guard !ed25519Verify true ed25519Test2Pub [] ed25519Test1Sig
#guard !ed25519Verify true (leBytes 32 p25519) [] ed25519Test1Sig

/-! ## Ed448 (RFC 8032 7.4) -/

-- The base point is on edwards448 (x^2 + y^2 = 1 + d x^2 y^2) and has order L.
#guard (ed448Bx * ed448Bx + ed448By * ed448By) % p448 ==
  (1 + ed448D * (ed448Bx * ed448Bx % p448) % p448 * (ed448By * ed448By % p448)) % p448
#guard ed448Eq (ed448Mul 448 ed448L ed448Base) ed448Zero
-- -----Blank and -----1 octet: public keys, signatures, verification.
#guard ed448PublicKey ed448TestBlankPriv == ed448TestBlankPub
#guard ed448Sign ed448TestBlankPriv [] == ed448TestBlankSig
#guard ed448PublicKey ed448Test1Priv == ed448Test1Pub
#guard ed448Sign ed448Test1Priv ed448Test1Msg == ed448Test1Sig
#guard [true, false].all fun c =>
  ed448Verify c ed448TestBlankPub [] ed448TestBlankSig &&
  ed448Verify c ed448Test1Pub ed448Test1Msg ed448Test1Sig
-- RFC 8032 5.2.7: a changed message, a signature under another key, S + L,
-- and a public key that does not decode (y = p) are refused.
#guard [true, false].all fun c =>
  !ed448Verify c ed448Test1Pub (hex "04") ed448Test1Sig &&
  !ed448Verify c ed448TestBlankPub ed448Test1Msg ed448Test1Sig &&
  !ed448Verify c ed448Test1Pub ed448Test1Msg
    (ed448Test1Sig.take 57 ++ leBytes 57 (leNat (ed448Test1Sig.drop 57) + ed448L)) &&
  !ed448Verify c (leBytes 57 p448) ed448Test1Msg ed448Test1Sig

/-! ## ECDH on the NIST curves (RFC 5903 8) -/

-- RFC 5903 8.1: secp256r1.
def ecdh256_i : Nat := 0xC88F01F510D9AC3F70A292DAA2316DE544E9AAB8AFE84049C62A9C57862D1433
def ecdh256_gix : Nat := 0xDAD0B65394221CF9B051E1FECA5787D098DFE637FC90B9EF945D0C3772581180
def ecdh256_giy : Nat := 0x5271A0461CDB8252D61F1C456FA3E59AB1F45B33ACCF5F58389E0577B8990BB3
def ecdh256_r : Nat := 0xC6EF9C5D78AE012A011164ACB397CE2088685D8F06BF9BE0B283AB46476BEE53
def ecdh256_grx : Nat := 0xD12DFB5289C8D4F81208B70270398C342296970A0BCCB74C736FC7554494BF63
def ecdh256_gry : Nat := 0x56FBF3CA366CC23E8157854C13C58D6AAC23F046ADA30F8353E74F33039872AB
def ecdh256_girx : Nat := 0xD6840F6B42F6EDAFD13116E0E12565202FEF8E9ECE7DCE03812464D04B9442DE
def ecdh256_giry : Nat := 0x522BDE0AF0D8585B8DEF9C183B5AE38F50235206A8674ECB5D98EDB20EB153A2

-- RFC 5903 8.2: secp384r1.
def ecdh384_i : Nat := 0x099F3C7034D4A2C699884D73A375A67F7624EF7C6B3C0F160647B67414DCE655E35B538041E649EE3FAEF896783AB194
def ecdh384_gix : Nat := 0x667842D7D180AC2CDE6F74F37551F55755C7645C20EF73E31634FE72B4C55EE6DE3AC808ACB4BDB4C88732AEE95F41AA
def ecdh384_giy : Nat := 0x9482ED1FC0EEB9CAFC4984625CCFC23F65032149E0E144ADA024181535A0F38EEB9FCFF3C2C947DAE69B4C634573A81C
def ecdh384_r : Nat := 0x41CB0779B4BDB85D47846725FBEC3C9430FAB46CC8DC5060855CC9BDA0AA2942E0308312916B8ED2960E4BD55A7448FC
def ecdh384_grx : Nat := 0xE558DBEF53EECDE3D3FCCFC1AEA08A89A987475D12FD950D83CFA41732BC509D0D1AC43A0336DEF96FDA41D0774A3571
def ecdh384_gry : Nat := 0xDCFBEC7AACF3196472169E838430367F66EEBE3C6E70C416DD5F0C68759DD1FFF83FA40142209DFF5EAAD96DB9E6386C
def ecdh384_girx : Nat := 0x11187331C279962D93D604243FD592CB9D0A926F422E47187521287E7156C5C4D603135569B9E9D09CF5D4A270F59746
def ecdh384_giry : Nat := 0xA2A9F38EF5CAFBE2347CF7EC24BDD5E624BC93BFA82771F40D1B65D06256A852C983135D4669F8792F2C1D55718AFBB4

-- RFC 5903 8.3: secp521r1.
def ecdh521_i : Nat := 0x0037ADE9319A89F4DABDB3EF411AACCCA5123C61ACAB57B5393DCE47608172A095AA85A30FE1C2952C6771D937BA9777F5957B2639BAB072462F68C27A57382D4A52
def ecdh521_gix : Nat := 0x0015417E84DBF28C0AD3C278713349DC7DF153C897A1891BD98BAB4357C9ECBEE1E3BF42E00B8E380AEAE57C2D107564941885942AF5A7F4601723C4195D176CED3E
def ecdh521_giy : Nat := 0x017CAE20B6641D2EEB695786D8C946146239D099E18E1D5A514C739D7CB4A10AD8A788015AC405D7799DC75E7B7D5B6CF2261A6A7F1507438BF01BEB6CA3926F9582
def ecdh521_r : Nat := 0x0145BA99A847AF43793FDD0E872E7CDFA16BE30FDC780F97BCCC3F078380201E9C677D600B343757A3BDBF2A3163E4C2F869CCA7458AA4A4EFFC311F5CB151685EB9
def ecdh521_grx : Nat := 0x00D0B3975AC4B799F5BEA16D5E13E9AF971D5E9B984C9F39728B5E5739735A219B97C356436ADC6E95BB0352F6BE64A6C2912D4EF2D0433CED2B6171640012D9460F
def ecdh521_gry : Nat := 0x015C68226383956E3BD066E797B623C27CE0EAC2F551A10C2C724D9852077B87220B6536C5C408A1D2AEBB8E86D678AE49CB57091F4732296579AB44FCD17F0FC56A
def ecdh521_girx : Nat := 0x01144C7D79AE6956BC8EDB8E7C787C4521CB086FA64407F97894E5E6B2D79B04D1427E73CA4BAA240A34786859810C06B3C715A3A8CC3151F2BEE417996D19F3DDEA
def ecdh521_giry : Nat := 0x01B901E6B17DB2947AC017D853EF1C1674E5CFE59CDA18D078E05D1B5242ADAA9FFC3C63EA05EDB1E13CE5B3A8E50C3EB622E8DA1B38E0BDD1F88569D6C99BAFFA43

-- The generators are on their curves.
#guard secp256r1.onCurve secp256r1.gx secp256r1.gy
#guard secp384r1.onCurve secp384r1.gx secp384r1.gy
#guard secp521r1.onCurve secp521r1.gx secp521r1.gy

/-- An RFC 5903 section 8 example: the initiator's private key i and public
key g^i, the responder's r and g^r, and the shared x-coordinate. -/
def ecdhExample (g : NamedGroup) (c : NistCurve) (i gix giy r grx gry girx : Nat) : Bool :=
  let iKey := beBytes c.coordLen i
  let rKey := beBytes c.coordLen r
  g.group.publicKey iKey == c.encode (some (gix, giy)) &&
  g.group.publicKey rKey == c.encode (some (grx, gry)) &&
  g.group.agree iKey (c.encode (some (grx, gry))) == some (beBytes c.coordLen girx) &&
  g.group.agree rKey (c.encode (some (gix, giy))) == some (beBytes c.coordLen girx)

#guard ecdhExample .secp256r1 secp256r1 ecdh256_i ecdh256_gix ecdh256_giy ecdh256_r ecdh256_grx ecdh256_gry
  ecdh256_girx
#guard ecdhExample .secp384r1 secp384r1 ecdh384_i ecdh384_gix ecdh384_giy ecdh384_r ecdh384_grx ecdh384_gry
  ecdh384_girx
#guard ecdhExample .secp521r1 secp521r1 ecdh521_i ecdh521_gix ecdh521_giy ecdh521_r ecdh521_grx ecdh521_gry
  ecdh521_girx
-- RFC 8446 4.2.8.2: a point off the curve, a coordinate of p or more, another
-- legacy_form, and another length are refused.
#guard NamedGroup.secp256r1.group.agree (beBytes 32 ecdh256_i)
  (secp256r1.encode (some (ecdh256_grx, ecdh256_gry + 1))) == none
/-- A point of secp256r1 with x = 0. -/
def p256X0Y : Nat := 0x66485c780e2f83d72433bd5d84a06bb6541c2af31dae871728bf856a174f93f4
-- (0, y) is on the curve and accepted. x = p fits in 32 octets without
-- wrapping and is 0 modulo p, so (p, y) satisfies the curve equation; only
-- the range check x < p refuses it.
#guard secp256r1.onCurve 0 p256X0Y
#guard secp256r1.decode (secp256r1.encode (some (0, p256X0Y))) == some (0, p256X0Y)
#guard secp256r1.p < 2 ^ 256 && secp256r1.onCurve secp256r1.p p256X0Y
#guard beNat (beBytes 32 secp256r1.p) == secp256r1.p
#guard secp256r1.decode (secp256r1.encode (some (secp256r1.p, p256X0Y))) == none
#guard NamedGroup.secp256r1.group.agree (beBytes 32 ecdh256_i)
  (secp256r1.encode (some (secp256r1.p, p256X0Y))) == none
-- secp521r1 has room above p in 66 octets: G with p added to y, or to x,
-- satisfies the curve equation modulo p and is refused for the range alone.
#guard secp521r1.gy + secp521r1.p < 2 ^ 528 && secp521r1.gx + secp521r1.p < 2 ^ 528
#guard secp521r1.onCurve secp521r1.gx (secp521r1.gy + secp521r1.p)
#guard secp521r1.onCurve (secp521r1.gx + secp521r1.p) secp521r1.gy
#guard secp521r1.decode (secp521r1.encode (some (secp521r1.gx, secp521r1.gy))) == some (secp521r1.gx, secp521r1.gy)
#guard secp521r1.decode (secp521r1.encode (some (secp521r1.gx, secp521r1.gy + secp521r1.p))) == none
#guard secp521r1.decode (secp521r1.encode (some (secp521r1.gx + secp521r1.p, secp521r1.gy))) == none
#guard NamedGroup.secp256r1.group.agree (beBytes 32 ecdh256_i)
  (byte 3 :: (secp256r1.encode (some (ecdh256_grx, ecdh256_gry))).tail) == none
#guard NamedGroup.secp256r1.group.agree (beBytes 32 ecdh256_i)
  ((secp256r1.encode (some (ecdh256_grx, ecdh256_gry))).dropLast) == none

/-! ## Finite field groups (RFC 7919 A; RFC 8446 4.2.8.1, 7.4.1) -/

/-- RFC 7919 A: p = 2^b - 2^(b-64) + {[2^(b-130) e] + X} * 2^64 - 1, so the
top and bottom 64 bits of each prime are ones, and p has b bits. -/
def ffdheShape (p b : Nat) : Bool :=
  p % 2 ^ 64 == 2 ^ 64 - 1 && p / 2 ^ (b - 64) == 2 ^ 64 - 1 && ffdheLen p == b / 8

#guard ffdheShape ffdhe2048P 2048
#guard ffdheShape ffdhe3072P 3072
#guard ffdheShape ffdhe4096P 4096
#guard ffdheShape ffdhe6144P 6144
#guard ffdheShape ffdhe8192P 8192
-- RFC 8446 4.2.8.1: 1 < Y < p-1, padded to the size of p.
#guard !ffdhePeerOk ffdhe2048P (beBytes 256 1)
#guard !ffdhePeerOk ffdhe2048P (beBytes 256 (ffdhe2048P - 1))
#guard ffdhePeerOk ffdhe2048P (beBytes 256 2)
#guard ffdhePeerOk ffdhe2048P (beBytes 256 (ffdhe2048P - 2))
#guard !ffdhePeerOk ffdhe2048P (beBytes 255 2)
-- Both sides of an ffdhe2048 exchange get the same 256-octet Z.
#guard NamedGroup.ffdhe2048.group.agree (beBytes 32 12345) (NamedGroup.ffdhe2048.group.publicKey (beBytes 32 678))
  == NamedGroup.ffdhe2048.group.agree (beBytes 32 678) (NamedGroup.ffdhe2048.group.publicKey (beBytes 32 12345))
#guard (NamedGroup.ffdhe2048.group.agree (beBytes 32 12345)
  (NamedGroup.ffdhe2048.group.publicKey (beBytes 32 678))).map (·.length) == some 256

/-! ## Inputs the definitions refuse -/

-- RFC 8446 7.1: Label has 1 to 249 octets, Context at most 255, Length is a uint16.
example : ¬ HkdfLabelOk [] [] 32 := by simp [HkdfLabelOk]
example : ¬ HkdfLabelOk (List.replicate 250 (byte 0x61)) [] 32 := by
  unfold HkdfLabelOk; simp only [List.length_replicate, List.length_nil]; norm_num
example : HkdfLabelOk (List.replicate 249 (byte 0x61)) [] 32 := by
  unfold HkdfLabelOk; simp only [List.length_replicate, List.length_nil]; norm_num
example : ¬ HkdfLabelOk (List.replicate 3 (byte 0x61)) (List.replicate 256 (byte 0)) 16 := by
  unfold HkdfLabelOk; simp only [List.length_replicate]; norm_num
example : ¬ HkdfLabelOk (List.replicate 3 (byte 0x61)) [] (2 ^ 16) := by simp [HkdfLabelOk]
-- RFC 5869 2.3: at most 255 blocks.
example : HkdfExpandOk sha256 (255 * 32) := by decide
example : ¬ HkdfExpandOk sha256 (255 * 32 + 1) := by decide
-- RFC 7748 6.1, RFC 8446 7.4.2: a small-order peer value gives the all-zero
-- secret, which the check refuses.
#guard x25519 alice25519 (zeros 32) == zeros 32
#guard (x25519Group true).agree alice25519 (zeros 32) == none
#guard (x25519Group false).agree alice25519 (zeros 32) == some (zeros 32)
#guard (x448Group true).agree alice448 (zeros 56) == none
-- RFC 8446 4.2.8.2: an X25519 key share of another length is refused.
#guard (x25519Group true).agree alice25519 (zeros 31) == none
#guard (x25519Group true).agree alice25519 (zeros 33) == none
-- RFC 7748 5: the top bit of an X25519 u-coordinate is ignored.
#guard x25519 alice25519 (x25519Base.dropLast ++ [byte 0x80]) == x25519 alice25519 x25519Base
-- RFC 5116 4: AES-128-GCM refuses a 15-octet key and an 11-octet nonce.
example : ¬ AeadAlg.aes128Gcm.params.Admits (zeros 15) (zeros 12) [] [] := by
  simp [AeadParams.Admits, AeadAlg.params]
example : ¬ AeadAlg.aes128Gcm.params.Admits (zeros 16) (zeros 11) [] [] := by
  simp [AeadParams.Admits, AeadAlg.params]
-- RFC 9001 5.3: no header protection, so no QUIC, for AES-128-CCM-8.
example : ¬ QuicAeadOk .aes128Ccm8 := by decide
example : QuicAeadOk .chacha20Poly1305 := by decide
-- RFC 8446 5.3: an AEAD whose nonces are at most 7 octets is not for TLS.
example : ¬ TlsAeadOk ⟨16, 7, 7, 100, 100, 116, (· + 16)⟩ := by simp [TlsAeadOk]

end CryptoSpec
