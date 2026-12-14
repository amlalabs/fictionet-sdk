import Quic.Spec.Core.Packets

section

namespace QuicSpec

/-! ## Header protection (RFC 9001 section 5.4) -/

/- RFC 9001 §5.4.2, verbatim:

   The header protection algorithm uses both the header protection key
   and a sample of the ciphertext from the packet Payload field.
-/
/-- 5.4.2: the sample is 16 bytes starting 4 bytes after the start of the
Packet Number field. -/
def hpSampleLen : Nat := 16

/- RFC 9001 §5.4.2, verbatim:

   The header protection algorithm uses both the header protection key
   and a sample of the ciphertext from the packet Payload field.
-/
def hpSample (pnOff : Nat) (pkt : Bytes) : Bytes := (pkt.drop (pnOff + 4)).take hpSampleLen

/- RFC 9001 §5.4.2, verbatim:

   An endpoint MUST discard packets that are not long enough to contain
   a complete sample.
-/
/-- 5.4.2: "An endpoint MUST discard packets that are not long enough to
contain a complete sample." -/
def SampleComplete (pnOff : Nat) (pkt : Bytes) : Prop := pnOff + 4 + hpSampleLen ≤ pkt.length

/- RFC 9001 §5.4.3, verbatim:

   This section defines the packet protection algorithm for
   AEAD_AES_128_GCM, AEAD_AES_128_CCM, and AEAD_AES_256_GCM.
   AEAD_AES_128_GCM and AEAD_AES_128_CCM use 128-bit AES in Electronic
   Codebook (ECB) mode.  AEAD_AES_256_GCM uses 256-bit AES in ECB mode.
   AES is defined in [AES].
-/
/- RFC 9001 §Appendix B, verbatim:

   k:  The size of the key in bits.  This is 128 for AEAD_AES_128_GCM
      and AEAD_AES_128_CCM; 256 for AEAD_AES_256_GCM.
-/
/-- Header protection ciphers (5.4.3, 5.4.4). -/
inductive HpCipher | aes128 | aes256 | chacha20
  deriving DecidableEq, Repr

/- RFC 9001 §5.4.3, verbatim:

   This section defines the packet protection algorithm for
   AEAD_AES_128_GCM, AEAD_AES_128_CCM, and AEAD_AES_256_GCM.
   AEAD_AES_128_GCM and AEAD_AES_128_CCM use 128-bit AES in Electronic
   Codebook (ECB) mode.  AEAD_AES_256_GCM uses 256-bit AES in ECB mode.
   AES is defined in [AES].
-/
/-- 5.4.3: "AEAD_AES_128_GCM and AEAD_AES_128_CCM use 128-bit AES ...
AEAD_AES_256_GCM uses 256-bit AES"; 5.4.4: ChaCha20 "uses a 256-bit key".
The header protection key length in bytes. -/
def HpCipher.keyLen : HpCipher → Nat
  | .aes128 => 16
  | .aes256 => 32
  | .chacha20 => 32

/- RFC 9001 §5.3, verbatim:

   The Authenticated Encryption with Associated Data (AEAD) function
   (see [AEAD]) used for QUIC packet protection is the AEAD that is
   negotiated for use with the TLS connection.  For example, if TLS is
   using the TLS_AES_128_GCM_SHA256 cipher suite, the AEAD_AES_128_GCM
   function is used.
-/
/-- The AEADs RFC 9001 defines header protection for (5.4.1). -/
inductive Aead | aes128gcm | aes128ccm | aes256gcm | chacha20poly1305
  deriving DecidableEq, Repr

/- RFC 9001 §5.4.3, verbatim:

   This section defines the packet protection algorithm for
   AEAD_AES_128_GCM, AEAD_AES_128_CCM, and AEAD_AES_256_GCM.
   AEAD_AES_128_GCM and AEAD_AES_128_CCM use 128-bit AES in Electronic
   Codebook (ECB) mode.  AEAD_AES_256_GCM uses 256-bit AES in ECB mode.
   AES is defined in [AES].

   This algorithm samples 16 bytes from the packet ciphertext.  This
   value is used as the input to AES-ECB.  In pseudocode, the header
   protection function is defined as:

   header_protection(hp_key, sample):
     mask = AES-ECB(hp_key, sample)
-/
/- RFC 9001 §5.4.4, verbatim:

   When AEAD_CHACHA20_POLY1305 is in use, header protection uses the raw
   ChaCha20 function as defined in Section 2.4 of [CHACHA].  This uses a
   256-bit key and 16 bytes sampled from the packet protection output.

   The first 4 bytes of the sampled ciphertext are the block counter.  A
   ChaCha20 implementation could take a 32-bit integer in place of a
   byte sequence, in which case, the byte sequence is interpreted as a
   little-endian value.

   The remaining 12 bytes are used as the nonce.  A ChaCha20
   implementation might take an array of three 32-bit integers in place
   of a byte sequence, in which case, the nonce bytes are interpreted as
   a sequence of 32-bit little-endian integers.

   The encryption mask is produced by invoking ChaCha20 to protect 5
   zero bytes.  In pseudocode, the header protection function is defined
   as:

   header_protection(hp_key, sample):
     counter = sample[0..3]
     nonce = sample[4..15]
     mask = ChaCha20(hp_key, counter, nonce, {0,0,0,0,0})
-/
/-- 5.4.3, 5.4.4: the header protection cipher of each AEAD. -/
def Aead.hpCipher : Aead → HpCipher
  | .aes128gcm | .aes128ccm => .aes128
  | .aes256gcm => .aes256
  | .chacha20poly1305 => .chacha20

/- RFC 9001 §5.4.1, verbatim:

   Before a TLS cipher suite can be used with QUIC, a header protection
   algorithm MUST be specified for the AEAD used with that cipher suite.
   This document defines algorithms for AEAD_AES_128_GCM,
   AEAD_AES_128_CCM, AEAD_AES_256_GCM (all these AES AEADs are defined
   in [AEAD]), and AEAD_CHACHA20_POLY1305 (defined in [CHACHA]).  Prior
   to TLS selecting a cipher suite, AES header protection is used
   (Section 5.4.3), matching the AEAD_AES_128_GCM packet protection.
-/
/-- 5.4.1: "Prior to TLS selecting a cipher suite, AES header protection is
used (Section 5.4.3), matching the AEAD_AES_128_GCM packet protection."
Initial packets are protected before (and independently of) the cipher
suite TLS selects; every other packet type uses the selected suite's AEAD
`suite`. -/
def hpCipherFor (pt : PacketType) (suite : Aead) : HpCipher :=
  match pt with
  | .initial => .aes128
  | _ => suite.hpCipher

/- RFC 9001 §5.4.3, verbatim:

   This section defines the packet protection algorithm for
   AEAD_AES_128_GCM, AEAD_AES_128_CCM, and AEAD_AES_256_GCM.
   AEAD_AES_128_GCM and AEAD_AES_128_CCM use 128-bit AES in Electronic
   Codebook (ECB) mode.  AEAD_AES_256_GCM uses 256-bit AES in ECB mode.
   AES is defined in [AES].

   This algorithm samples 16 bytes from the packet ciphertext.  This
   value is used as the input to AES-ECB.  In pseudocode, the header
   protection function is defined as:

   header_protection(hp_key, sample):
     mask = AES-ECB(hp_key, sample)
-/
/- RFC 9001 §5.4.4, verbatim:

   When AEAD_CHACHA20_POLY1305 is in use, header protection uses the raw
   ChaCha20 function as defined in Section 2.4 of [CHACHA].  This uses a
   256-bit key and 16 bytes sampled from the packet protection output.

   The first 4 bytes of the sampled ciphertext are the block counter.  A
   ChaCha20 implementation could take a 32-bit integer in place of a
   byte sequence, in which case, the byte sequence is interpreted as a
   little-endian value.

   The remaining 12 bytes are used as the nonce.  A ChaCha20
   implementation might take an array of three 32-bit integers in place
   of a byte sequence, in which case, the nonce bytes are interpreted as
   a sequence of 32-bit little-endian integers.

   The encryption mask is produced by invoking ChaCha20 to protect 5
   zero bytes.  In pseudocode, the header protection function is defined
   as:

   header_protection(hp_key, sample):
     counter = sample[0..3]
     nonce = sample[4..15]
     mask = ChaCha20(hp_key, counter, nonce, {0,0,0,0,0})
-/
/-- Primitives defined outside these RFCs (FIPS 197, RFC 8439 2.4). -/
structure HpPrims where
  /-- AES in ECB mode on one 16-byte block, with a 16- or 32-byte key. -/
  aesEcb : Bytes → Bytes → Bytes
  /-- Raw ChaCha20 (RFC 8439 2.4): key, 32-bit block counter, 12-byte
  nonce, plaintext; returns the ciphertext. -/
  chacha20 : Bytes → Nat → Bytes → Bytes → Bytes

/- RFC 9001 §5.4.3, verbatim:

   This section defines the packet protection algorithm for
   AEAD_AES_128_GCM, AEAD_AES_128_CCM, and AEAD_AES_256_GCM.
   AEAD_AES_128_GCM and AEAD_AES_128_CCM use 128-bit AES in Electronic
   Codebook (ECB) mode.  AEAD_AES_256_GCM uses 256-bit AES in ECB mode.
   AES is defined in [AES].

   This algorithm samples 16 bytes from the packet ciphertext.  This
   value is used as the input to AES-ECB.  In pseudocode, the header
   protection function is defined as:

   header_protection(hp_key, sample):
     mask = AES-ECB(hp_key, sample)
-/
/- RFC 9001 §5.4.4, verbatim:

   When AEAD_CHACHA20_POLY1305 is in use, header protection uses the raw
   ChaCha20 function as defined in Section 2.4 of [CHACHA].  This uses a
   256-bit key and 16 bytes sampled from the packet protection output.

   The first 4 bytes of the sampled ciphertext are the block counter.  A
   ChaCha20 implementation could take a 32-bit integer in place of a
   byte sequence, in which case, the byte sequence is interpreted as a
   little-endian value.

   The remaining 12 bytes are used as the nonce.  A ChaCha20
   implementation might take an array of three 32-bit integers in place
   of a byte sequence, in which case, the nonce bytes are interpreted as
   a sequence of 32-bit little-endian integers.

   The encryption mask is produced by invoking ChaCha20 to protect 5
   zero bytes.  In pseudocode, the header protection function is defined
   as:

   header_protection(hp_key, sample):
     counter = sample[0..3]
     nonce = sample[4..15]
     mask = ChaCha20(hp_key, counter, nonce, {0,0,0,0,0})
-/
/-- 5.4.3 and 5.4.4: the mask. AES: `AES-ECB(hp_key, sample)`. ChaCha20:
counter = sample[0..3] read little-endian, nonce = sample[4..15], mask =
ChaCha20 applied to 5 zero bytes. Only the first 5 bytes are used (5.4.1). -/
def hpMask (P : HpPrims) (c : HpCipher) (hpKey sample : Bytes) : Bytes :=
  match c with
  | .aes128 | .aes256 => (P.aesEcb hpKey sample).take 5
  | .chacha20 => P.chacha20 hpKey (Wire.leNat (toWire (sample.take 4))) (sample.drop 4) [0, 0, 0, 0, 0]

/-- XOR `m` into `pkt` starting at `start`. -/
def xorAt (pkt : Bytes) (start : Nat) (m : Bytes) : Bytes :=
  pkt.mapIdx fun i b => if start ≤ i ∧ i < start + m.length then b ^^^ m.getD (i - start) 0 else b

/- RFC 9001 §5.4, verbatim:

   This protection applies to the least significant bits of the first
   byte, plus the Packet Number field.  The four least significant bits
   of the first byte are protected for packets with long headers; the
   five least significant bits of the first byte are protected for
   packets with short headers.  For both header forms, this covers the
   reserved bits and the Packet Number Length field; the Key Phase bit
   is also protected for packets with a short header.
-/
/-- 5.4.1: the first-byte bits header protection covers: 4 for long headers,
5 for short headers. -/
def hpByte0Mask (long : Bool) : UInt8 := if long then 0x0f else 0x1f

/- RFC 9001 §5.4.1, verbatim:

   Header protection is applied after packet protection is applied (see
   Section 5.3).  The ciphertext of the packet is sampled and used as
   input to an encryption algorithm.  The algorithm used depends on the
   negotiated AEAD.

   The output of this algorithm is a 5-byte mask that is applied to the
   protected header fields using exclusive OR.  The least significant
   bits of the first byte of the packet are masked by the least
   significant bits of the first mask byte, and the packet number is
   masked with the remaining bytes.  Any unused bytes of mask that might
   result from a shorter packet number encoding are unused.

   Figure 6 shows a sample algorithm for applying header protection.
   Removing header protection only differs in the order in which the
   packet number length (pn_length) is determined (here "^" is used to
   represent exclusive OR).

   mask = header_protection(hp_key, sample)
   pn_length = (packet[0] & 0x03) + 1
   if (packet[0] & 0x80) == 0x80:
      # Long header: 4 bits masked
      packet[0] ^= mask[0] & 0x0f
   else:
      # Short header: 5 bits masked
      packet[0] ^= mask[0] & 0x1f

   # pn_offset is the start of the Packet Number field.
   packet[pn_offset:pn_offset+pn_length] ^= mask[1:1+pn_length]

                   Figure 6: Header Protection Pseudocode

   Specific header protection functions are defined based on the
   selected cipher suite; see Section 5.4.3 and Section 5.4.4.

   Figure 7 shows an example long header packet (Initial) and a short
   header packet (1-RTT).  Figure 7 shows the fields in each header that
   are covered by header protection and the portion of the protected
   packet payload that is sampled.

   Initial Packet {
     Header Form (1) = 1,
     Fixed Bit (1) = 1,
     Long Packet Type (2) = 0,
     Reserved Bits (2),         # Protected
     Packet Number Length (2),  # Protected
     Version (32),
     DCID Len (8),
     Destination Connection ID (0..160),
     SCID Len (8),
     Source Connection ID (0..160),
     Token Length (i),
     Token (..),
     Length (i),
     Packet Number (8..32),     # Protected
     Protected Payload (0..24), # Skipped Part
     Protected Payload (128),   # Sampled Part
     Protected Payload (..)     # Remainder
   }

   1-RTT Packet {
     Header Form (1) = 0,
     Fixed Bit (1) = 1,
     Spin Bit (1),
     Reserved Bits (2),         # Protected
     Key Phase (1),             # Protected
     Packet Number Length (2),  # Protected
     Destination Connection ID (0..160),
     Packet Number (8..32),     # Protected
     Protected Payload (0..24), # Skipped Part
     Protected Payload (128),   # Sampled Part
     Protected Payload (..),    # Remainder
   }

             Figure 7: Header Protection and Ciphertext Sample

   Before a TLS cipher suite can be used with QUIC, a header protection
   algorithm MUST be specified for the AEAD used with that cipher suite.
   This document defines algorithms for AEAD_AES_128_GCM,
   AEAD_AES_128_CCM, AEAD_AES_256_GCM (all these AES AEADs are defined
   in [AEAD]), and AEAD_CHACHA20_POLY1305 (defined in [CHACHA]).  Prior
   to TLS selecting a cipher suite, AES header protection is used
   (Section 5.4.3), matching the AEAD_AES_128_GCM packet protection.
-/
/-- 5.4.1, Figure 6: apply header protection to an unprotected packet whose
Packet Number field starts at `pnOff`. `pn_length` comes from the
unprotected first byte. -/
def hpApply (mask : Bytes) (pnOff : Nat) (pkt : Bytes) : Bytes :=
  let long := (pkt.headD 0) &&& 0x80 == 0x80
  let pnLen := ((pkt.headD 0) &&& 0x03).toNat + 1
  let p1 := xorAt pkt 0 [(mask.getD 0 0) &&& hpByte0Mask long]
  xorAt p1 pnOff ((mask.drop 1).take pnLen)

/- RFC 9001 §5.4.1, verbatim:

   Header protection is applied after packet protection is applied (see
   Section 5.3).  The ciphertext of the packet is sampled and used as
   input to an encryption algorithm.  The algorithm used depends on the
   negotiated AEAD.

   The output of this algorithm is a 5-byte mask that is applied to the
   protected header fields using exclusive OR.  The least significant
   bits of the first byte of the packet are masked by the least
   significant bits of the first mask byte, and the packet number is
   masked with the remaining bytes.  Any unused bytes of mask that might
   result from a shorter packet number encoding are unused.

   Figure 6 shows a sample algorithm for applying header protection.
   Removing header protection only differs in the order in which the
   packet number length (pn_length) is determined (here "^" is used to
   represent exclusive OR).

   mask = header_protection(hp_key, sample)
   pn_length = (packet[0] & 0x03) + 1
   if (packet[0] & 0x80) == 0x80:
      # Long header: 4 bits masked
      packet[0] ^= mask[0] & 0x0f
   else:
      # Short header: 5 bits masked
      packet[0] ^= mask[0] & 0x1f

   # pn_offset is the start of the Packet Number field.
   packet[pn_offset:pn_offset+pn_length] ^= mask[1:1+pn_length]

                   Figure 6: Header Protection Pseudocode

   Specific header protection functions are defined based on the
   selected cipher suite; see Section 5.4.3 and Section 5.4.4.

   Figure 7 shows an example long header packet (Initial) and a short
   header packet (1-RTT).  Figure 7 shows the fields in each header that
   are covered by header protection and the portion of the protected
   packet payload that is sampled.

   Initial Packet {
     Header Form (1) = 1,
     Fixed Bit (1) = 1,
     Long Packet Type (2) = 0,
     Reserved Bits (2),         # Protected
     Packet Number Length (2),  # Protected
     Version (32),
     DCID Len (8),
     Destination Connection ID (0..160),
     SCID Len (8),
     Source Connection ID (0..160),
     Token Length (i),
     Token (..),
     Length (i),
     Packet Number (8..32),     # Protected
     Protected Payload (0..24), # Skipped Part
     Protected Payload (128),   # Sampled Part
     Protected Payload (..)     # Remainder
   }

   1-RTT Packet {
     Header Form (1) = 0,
     Fixed Bit (1) = 1,
     Spin Bit (1),
     Reserved Bits (2),         # Protected
     Key Phase (1),             # Protected
     Packet Number Length (2),  # Protected
     Destination Connection ID (0..160),
     Packet Number (8..32),     # Protected
     Protected Payload (0..24), # Skipped Part
     Protected Payload (128),   # Sampled Part
     Protected Payload (..),    # Remainder
   }

             Figure 7: Header Protection and Ciphertext Sample

   Before a TLS cipher suite can be used with QUIC, a header protection
   algorithm MUST be specified for the AEAD used with that cipher suite.
   This document defines algorithms for AEAD_AES_128_GCM,
   AEAD_AES_128_CCM, AEAD_AES_256_GCM (all these AES AEADs are defined
   in [AEAD]), and AEAD_CHACHA20_POLY1305 (defined in [CHACHA]).  Prior
   to TLS selecting a cipher suite, AES header protection is used
   (Section 5.4.3), matching the AEAD_AES_128_GCM packet protection.
-/
/-- 5.4.1: removal differs only in that `pn_length` is read after unmasking
the first byte. -/
def hpRemove (mask : Bytes) (pnOff : Nat) (pkt : Bytes) : Bytes :=
  let long := (pkt.headD 0) &&& 0x80 == 0x80
  let p1 := xorAt pkt 0 [(mask.getD 0 0) &&& hpByte0Mask long]
  let pnLen := ((p1.headD 0) &&& 0x03).toNat + 1
  xorAt p1 pnOff ((mask.drop 1).take pnLen)

/- RFC 9001 §5.4.1, verbatim:

   Header protection is applied after packet protection is applied (see
   Section 5.3).  The ciphertext of the packet is sampled and used as
   input to an encryption algorithm.  The algorithm used depends on the
   negotiated AEAD.
-/
/-- 5.4: the protected packet a sender puts on the wire, from the image with
the packet number in the clear and the payload already AEAD-protected
(5.4.1: "Header protection is applied after packet protection"). The sample
lies past the packet number field, so it is the same before and after. -/
def HpProtected (P : HpPrims) (pt : PacketType) (suite : Aead) (hpKey : Bytes) (pnOff : Nat)
    (image wire : Bytes) : Prop :=
  hpKey.length = (hpCipherFor pt suite).keyLen ∧
  SampleComplete pnOff image ∧
  wire = hpApply (hpMask P (hpCipherFor pt suite) hpKey (hpSample pnOff image)) pnOff image

/- RFC 9001 §5.4.1, verbatim:

   Header protection is applied after packet protection is applied (see
   Section 5.3).  The ciphertext of the packet is sampled and used as
   input to an encryption algorithm.  The algorithm used depends on the
   negotiated AEAD.

   The output of this algorithm is a 5-byte mask that is applied to the
   protected header fields using exclusive OR.  The least significant
   bits of the first byte of the packet are masked by the least
   significant bits of the first mask byte, and the packet number is
   masked with the remaining bytes.  Any unused bytes of mask that might
   result from a shorter packet number encoding are unused.

   Figure 6 shows a sample algorithm for applying header protection.
   Removing header protection only differs in the order in which the
   packet number length (pn_length) is determined (here "^" is used to
   represent exclusive OR).

   mask = header_protection(hp_key, sample)
   pn_length = (packet[0] & 0x03) + 1
   if (packet[0] & 0x80) == 0x80:
      # Long header: 4 bits masked
      packet[0] ^= mask[0] & 0x0f
   else:
      # Short header: 5 bits masked
      packet[0] ^= mask[0] & 0x1f

   # pn_offset is the start of the Packet Number field.
   packet[pn_offset:pn_offset+pn_length] ^= mask[1:1+pn_length]

                   Figure 6: Header Protection Pseudocode

   Specific header protection functions are defined based on the
   selected cipher suite; see Section 5.4.3 and Section 5.4.4.

   Figure 7 shows an example long header packet (Initial) and a short
   header packet (1-RTT).  Figure 7 shows the fields in each header that
   are covered by header protection and the portion of the protected
   packet payload that is sampled.

   Initial Packet {
     Header Form (1) = 1,
     Fixed Bit (1) = 1,
     Long Packet Type (2) = 0,
     Reserved Bits (2),         # Protected
     Packet Number Length (2),  # Protected
     Version (32),
     DCID Len (8),
     Destination Connection ID (0..160),
     SCID Len (8),
     Source Connection ID (0..160),
     Token Length (i),
     Token (..),
     Length (i),
     Packet Number (8..32),     # Protected
     Protected Payload (0..24), # Skipped Part
     Protected Payload (128),   # Sampled Part
     Protected Payload (..)     # Remainder
   }

   1-RTT Packet {
     Header Form (1) = 0,
     Fixed Bit (1) = 1,
     Spin Bit (1),
     Reserved Bits (2),         # Protected
     Key Phase (1),             # Protected
     Packet Number Length (2),  # Protected
     Destination Connection ID (0..160),
     Packet Number (8..32),     # Protected
     Protected Payload (0..24), # Skipped Part
     Protected Payload (128),   # Sampled Part
     Protected Payload (..),    # Remainder
   }

             Figure 7: Header Protection and Ciphertext Sample

   Before a TLS cipher suite can be used with QUIC, a header protection
   algorithm MUST be specified for the AEAD used with that cipher suite.
   This document defines algorithms for AEAD_AES_128_GCM,
   AEAD_AES_128_CCM, AEAD_AES_256_GCM (all these AES AEADs are defined
   in [AEAD]), and AEAD_CHACHA20_POLY1305 (defined in [CHACHA]).  Prior
   to TLS selecting a cipher suite, AES header protection is used
   (Section 5.4.3), matching the AEAD_AES_128_GCM packet protection.
-/
/-- 5.4: what a receiver recovers. -/
def hpUnprotect (P : HpPrims) (c : HpCipher) (hpKey : Bytes) (pnOff : Nat) (wire : Bytes) : Bytes :=
  hpRemove (hpMask P c hpKey (hpSample pnOff wire)) pnOff wire

/- RFC 9001 §5.4.2, verbatim:

   The header protection algorithm uses both the header protection key
   and a sample of the ciphertext from the packet Payload field.

   The same number of bytes are always sampled, but an allowance needs
   to be made for the removal of protection by a receiving endpoint,
   which will not know the length of the Packet Number field.  The
   sample of ciphertext is taken starting from an offset of 4 bytes
   after the start of the Packet Number field.  That is, in sampling
   packet ciphertext for header protection, the Packet Number field is
   assumed to be 4 bytes long (its maximum possible encoded length).

   An endpoint MUST discard packets that are not long enough to contain
   a complete sample.

   To ensure that sufficient data is available for sampling, packets are
   padded so that the combined lengths of the encoded packet number and
   protected payload is at least 4 bytes longer than the sample required
   for header protection.  The cipher suites defined in [TLS13] -- other
   than TLS_AES_128_CCM_8_SHA256, for which a header protection scheme
   is not defined in this document -- have 16-byte expansions and
   16-byte header protection samples.  This results in needing at least
   3 bytes of frames in the unprotected payload if the packet number is
   encoded on a single byte, or 2 bytes of frames for a 2-byte packet
   number encoding.

   The sampled ciphertext can be determined by the following pseudocode:

   # pn_offset is the start of the Packet Number field.
   sample_offset = pn_offset + 4
   sample = packet[sample_offset..sample_offset+sample_length]

   Where the packet number offset of a short header packet can be
   calculated as:

   pn_offset = 1 + len(connection_id)

   And the packet number offset of a long header packet can be
   calculated as:

   pn_offset = 7 + len(destination_connection_id) +
                   len(source_connection_id) +
                   len(payload_length)
   if packet_type == Initial:
       pn_offset += len(token_length) +
                    len(token)

   For example, for a packet with a short header, an 8-byte connection
   ID, and protected with AEAD_AES_128_GCM, the sample takes bytes 13 to
   28 inclusive (using zero-based indexing).

   Multiple QUIC packets might be included in the same UDP datagram.
   Each packet is handled separately.
-/
/-- 5.4.2: offset of the Packet Number field in a long header (Initial
adds Token Length and Token); computable from the protected packet. -/
def pnOffsetLong (dcidLen scidLen lengthFieldLen : Nat) (initialTokenFields : Nat) : Nat :=
  7 + dcidLen + scidLen + lengthFieldLen + initialTokenFields

/-! ## Packet numbers (RFC 9000 12.3, 17.1, Appendix A.2, A.3) -/

/- RFC 9000 §12.3, verbatim:

   The packet number is an integer in the range 0 to 2^62-1.  This
   number is used in determining the cryptographic nonce for packet
   protection.  Each endpoint maintains a separate packet number for
   sending and receiving.
-/
/-- 12.3: packet numbers are in 0..2^62-1. -/
def pnMax : Nat := 2 ^ 62 - 1

/- RFC 9000 §17.1, verbatim:

   At a receiver, protection of the packet number is removed prior to
   recovering the full packet number.  The full packet number is then
   reconstructed based on the number of significant bits present, the
   value of those bits, and the largest packet number received in a
   successfully authenticated packet.  Recovering the full packet number
   is necessary to successfully complete the removal of packet
   protection.

   Once header protection is removed, the packet number is decoded by
   finding the packet number value that is closest to the next expected
   packet.  The next expected packet is the highest received packet
   number plus one.  Pseudocode and an example for packet number
   decoding can be found in Appendix A.3.
-/
/- RFC 9000 §Appendix A.3, verbatim:

   The pseudocode in Figure 47 includes an example algorithm for
   decoding packet numbers after header protection has been removed.

   The DecodePacketNumber function takes three arguments:

   *  largest_pn is the largest packet number that has been successfully
      processed in the current packet number space.

   *  truncated_pn is the value of the Packet Number field.

   *  pn_nbits is the number of bits in the Packet Number field (8, 16,
      24, or 32).

   DecodePacketNumber(largest_pn, truncated_pn, pn_nbits):
      expected_pn  = largest_pn + 1
      pn_win       = 1 << pn_nbits
      pn_hwin      = pn_win / 2
      pn_mask      = pn_win - 1
      // The incoming packet number should be greater than
      // expected_pn - pn_hwin and less than or equal to
      // expected_pn + pn_hwin
      //
      // This means we cannot just strip the trailing bits from
      // expected_pn and add the truncated_pn because that might
      // yield a value outside the window.
      //
      // The following code calculates a candidate value and
      // makes sure it's within the packet number window.
      // Note the extra checks to prevent overflow and underflow.
      candidate_pn = (expected_pn & ~pn_mask) | truncated_pn
      if candidate_pn <= expected_pn - pn_hwin and
         candidate_pn < (1 << 62) - pn_win:
         return candidate_pn + pn_win
      if candidate_pn > expected_pn + pn_hwin and
         candidate_pn >= pn_win:
         return candidate_pn - pn_win
      return candidate_pn

             Figure 47: Sample Packet Number Decoding Algorithm

   For example, if the highest successfully authenticated packet had a
   packet number of 0xa82f30ea, then a packet containing a 16-bit value
   of 0x9b32 will be decoded as 0xa82f9b32.
-/
/-- 17.1 and A.3: Figure 47's recovered packet number, before the separate
packet-number range check. The overflow guard suppresses adding a window;
it does not subtract a window from an already out-of-range candidate.
`expected` is the largest successfully processed packet number plus one.
This is the shared sample reconstruction `SerialArithmetic.Quic.appendixCandidate`
(core/verification/serial-spec); `QuicSpec.PnEquivalence.pnDecode_eq` proves it
is the Figure 47 inequalities this spec stated before. -/
def PnDecode (expected pnLen truncated full : Nat) : Prop :=
  full = SerialArithmetic.Quic.appendixCandidate expected pnLen truncated

/- RFC 9000 §17.1, verbatim:

   After an acknowledgment is received for a packet number space, the
   sender MUST use a packet number size able to represent more than
   twice as large a range as the difference between the largest
   acknowledged packet number and the packet number being sent.  A peer
   receiving the packet will then correctly decode the packet number,
   unless the packet is delayed in transit such that it arrives after
   many higher-numbered packets have been received.  An endpoint SHOULD
   use a large enough packet number encoding to allow the packet number
   to be recovered even if the packet arrives after packets that are
   sent afterwards.
-/
/-- 17.1: the Packet Number field length a sender may use. Before any
acknowledgment in the space, the full packet number (no truncation). After,
"more than twice as large a range as the difference between the largest
acknowledged packet number and the packet number being sent". -/
def PnLenOk (largestAcked : Option Nat) (pn pnLen : Nat) : Prop :=
  1 ≤ pnLen ∧ pnLen ≤ 4 ∧
  match largestAcked with
  | none => pn < 2 ^ (8 * pnLen)
  | some la => 2 ^ (8 * pnLen) > 2 * (pn - la)

/- RFC 9000 §17.1, verbatim:

   Packet numbers are integers in the range 0 to 2^62-1 (Section 12.3).
   When present in long or short packet headers, they are encoded in 1
   to 4 bytes.  The number of bits required to represent the packet
   number is reduced by including only the least significant bits of the
   packet number.
-/
/-- The truncated value written in the header: the low `8*pnLen` bits. -/
def pnTruncate (pn pnLen : Nat) : Nat := pn % 2 ^ (8 * pnLen)


/-! ## Retry integrity (RFC 9001 5.8, RFC 9369 3.3.3) -/

/- RFC 9001 §5.8, verbatim:

   *  The secret key, K, is 128 bits equal to
      0xbe0c690b9f66575a1d766b54e368c84e.
-/
/- RFC 9369 §3.3.3, verbatim:

   The key and nonce used for the Retry Integrity Tag (Section 5.8 of
   [QUIC-TLS]) change to:

   secret =
     0xc4dd2484d681aefa4ff4d69c2c20299984a765a5d3c31982f38fc74162155e9f
   key = 0x8fb4b01b56ac48e260fbcbcead7ccc92
   nonce = 0xd86969bc2d7c6d9990efb04a

   The secret is the sha256sum of "QUICv2 retry secret".  The key and
   nonce are derived from this secret with the labels "quicv2 key" and
   "quicv2 iv", respectively.
-/
/-- RFC 9001 5.8 (v1) and RFC 9369 3.3.3 (v2): the AES-128-GCM key. -/
def retryKey : Version → Bytes
  | .v1 => ofHex "be0c690b9f66575a1d766b54e368c84e"
  | .v2 => ofHex "8fb4b01b56ac48e260fbcbcead7ccc92"

/- RFC 9001 §5.8, verbatim:

   *  The nonce, N, is 96 bits equal to 0x461599d35d632bf2239825bb.
-/
/- RFC 9369 §3.3.3, verbatim:

   The key and nonce used for the Retry Integrity Tag (Section 5.8 of
   [QUIC-TLS]) change to:

   secret =
     0xc4dd2484d681aefa4ff4d69c2c20299984a765a5d3c31982f38fc74162155e9f
   key = 0x8fb4b01b56ac48e260fbcbcead7ccc92
   nonce = 0xd86969bc2d7c6d9990efb04a

   The secret is the sha256sum of "QUICv2 retry secret".  The key and
   nonce are derived from this secret with the labels "quicv2 key" and
   "quicv2 iv", respectively.
-/
/-- The 96-bit nonce. -/
def retryNonce : Version → Bytes
  | .v1 => ofHex "461599d35d632bf2239825bb"
  | .v2 => ofHex "d86969bc2d7c6d9990efb04a"

/- RFC 9001 §5.8, verbatim:

   *  The associated data, A, is the contents of the Retry Pseudo-
      Packet, as illustrated in Figure 8:

   Retry Pseudo-Packet {
     ODCID Length (8),
     Original Destination Connection ID (0..160),
     Header Form (1) = 1,
     Fixed Bit (1) = 1,
     Long Packet Type (2) = 3,
     Unused (4),
     Version (32),
     DCID Len (8),
     Destination Connection ID (0..160),
     SCID Len (8),
     Source Connection ID (0..160),
     Retry Token (..),
   }
-/
/-- RFC 9001 Figure 8: the Retry Pseudo-Packet is ODCID Length, Original
Destination Connection ID, then the Retry packet without its tag
(`retryWithoutTag`). -/
def retryPseudoPacket (odcid untagged : Bytes) : Bytes :=
  [UInt8.ofNat odcid.length] ++ odcid ++ untagged

/-- AES-128-GCM (NIST SP 800-38D): key, nonce, associated data, plaintext;
returns ciphertext followed by the 16-byte tag. -/
abbrev AesGcm128 := Bytes → Bytes → Bytes → Bytes → Bytes

/- RFC 9001 §5.8, verbatim:

   The Retry Integrity Tag is a 128-bit field that is computed as the
   output of AEAD_AES_128_GCM [AEAD] used with the following inputs:

   *  The secret key, K, is 128 bits equal to
      0xbe0c690b9f66575a1d766b54e368c84e.

   *  The nonce, N, is 96 bits equal to 0x461599d35d632bf2239825bb.

   *  The plaintext, P, is empty.

   *  The associated data, A, is the contents of the Retry Pseudo-
      Packet, as illustrated in Figure 8:

   Retry Pseudo-Packet {
     ODCID Length (8),
     Original Destination Connection ID (0..160),
     Header Form (1) = 1,
     Fixed Bit (1) = 1,
     Long Packet Type (2) = 3,
     Unused (4),
     Version (32),
     DCID Len (8),
     Destination Connection ID (0..160),
     SCID Len (8),
     Source Connection ID (0..160),
     Retry Token (..),
   }
-/
/-- RFC 9001 5.8: the tag is the AES-128-GCM output for the empty plaintext
with the pseudo-packet as associated data. `retryBytes` is the whole Retry
packet as received. -/
def RetryTagValid (gcm : AesGcm128) (v : Version) (odcid retryBytes : Bytes) : Prop :=
  16 ≤ retryBytes.length ∧
  retryBytes.drop (retryBytes.length - 16) =
    gcm (retryKey v) (retryNonce v) (retryPseudoPacket odcid (retryBytes.take (retryBytes.length - 16))) []


end QuicSpec

end
