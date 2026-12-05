
section
namespace Tls

/-! Appendix B.4 cipher suites. -/
namespace Suite
/- RFC text (verbatim):
RFC 8446 Appendix B.4:
  This specification defines the following cipher suites for use with
  TLS 1.3.

             +------------------------------+-------------+
             | Description                  | Value       |
             +------------------------------+-------------+
             | TLS_AES_128_GCM_SHA256       | {0x13,0x01} |
             |                              |             |
             | TLS_AES_256_GCM_SHA384       | {0x13,0x02} |
             |                              |             |
             | TLS_CHACHA20_POLY1305_SHA256 | {0x13,0x03} |
             |                              |             |
             | TLS_AES_128_CCM_SHA256       | {0x13,0x04} |
             |                              |             |
             | TLS_AES_128_CCM_8_SHA256     | {0x13,0x05} |
             +------------------------------+-------------+
-/
def aes128GcmSha256 : UInt16 := 0x1301
/- RFC text (verbatim):
RFC 8446 Appendix B.4:
  This specification defines the following cipher suites for use with
  TLS 1.3.

             +------------------------------+-------------+
             | Description                  | Value       |
             +------------------------------+-------------+
             | TLS_AES_128_GCM_SHA256       | {0x13,0x01} |
             |                              |             |
             | TLS_AES_256_GCM_SHA384       | {0x13,0x02} |
             |                              |             |
             | TLS_CHACHA20_POLY1305_SHA256 | {0x13,0x03} |
             |                              |             |
             | TLS_AES_128_CCM_SHA256       | {0x13,0x04} |
             |                              |             |
             | TLS_AES_128_CCM_8_SHA256     | {0x13,0x05} |
             +------------------------------+-------------+
-/
def aes256GcmSha384 : UInt16 := 0x1302
/- RFC text (verbatim):
RFC 8446 Appendix B.4:
  This specification defines the following cipher suites for use with
  TLS 1.3.

             +------------------------------+-------------+
             | Description                  | Value       |
             +------------------------------+-------------+
             | TLS_AES_128_GCM_SHA256       | {0x13,0x01} |
             |                              |             |
             | TLS_AES_256_GCM_SHA384       | {0x13,0x02} |
             |                              |             |
             | TLS_CHACHA20_POLY1305_SHA256 | {0x13,0x03} |
             |                              |             |
             | TLS_AES_128_CCM_SHA256       | {0x13,0x04} |
             |                              |             |
             | TLS_AES_128_CCM_8_SHA256     | {0x13,0x05} |
             +------------------------------+-------------+
-/
def chacha20Poly1305Sha256 : UInt16 := 0x1303
/- RFC text (verbatim):
RFC 8446 Appendix B.4:
  This specification defines the following cipher suites for use with
  TLS 1.3.

             +------------------------------+-------------+
             | Description                  | Value       |
             +------------------------------+-------------+
             | TLS_AES_128_GCM_SHA256       | {0x13,0x01} |
             |                              |             |
             | TLS_AES_256_GCM_SHA384       | {0x13,0x02} |
             |                              |             |
             | TLS_CHACHA20_POLY1305_SHA256 | {0x13,0x03} |
             |                              |             |
             | TLS_AES_128_CCM_SHA256       | {0x13,0x04} |
             |                              |             |
             | TLS_AES_128_CCM_8_SHA256     | {0x13,0x05} |
             +------------------------------+-------------+
-/
def aes128CcmSha256 : UInt16 := 0x1304
/- RFC text (verbatim):
RFC 8446 Appendix B.4:
  This specification defines the following cipher suites for use with
  TLS 1.3.

             +------------------------------+-------------+
             | Description                  | Value       |
             +------------------------------+-------------+
             | TLS_AES_128_GCM_SHA256       | {0x13,0x01} |
             |                              |             |
             | TLS_AES_256_GCM_SHA384       | {0x13,0x02} |
             |                              |             |
             | TLS_CHACHA20_POLY1305_SHA256 | {0x13,0x03} |
             |                              |             |
             | TLS_AES_128_CCM_SHA256       | {0x13,0x04} |
             |                              |             |
             | TLS_AES_128_CCM_8_SHA256     | {0x13,0x05} |
             +------------------------------+-------------+
-/
def aes128Ccm8Sha256 : UInt16 := 0x1305
end Suite

/- RFC text (verbatim):
RFC 8446 Appendix B.4:
  A symmetric cipher suite defines the pair of the AEAD algorithm and
  hash algorithm to be used with HKDF.  Cipher suite names follow the
  naming convention:

     CipherSuite TLS_AEAD_HASH = VALUE;

     +-----------+------------------------------------------------+
     | Component | Contents                                       |
     +-----------+------------------------------------------------+
     | TLS       | The string "TLS"                               |
     |           |                                                |
     | AEAD      | The AEAD algorithm used for record protection  |
     |           |                                                |
     | HASH      | The hash algorithm used with HKDF              |
     |           |                                                |
     | VALUE     | The two-byte ID assigned for this cipher suite |
     +-----------+------------------------------------------------+

RFC 8446 Appendix B.4:
  This specification defines the following cipher suites for use with
  TLS 1.3.

             +------------------------------+-------------+
             | Description                  | Value       |
             +------------------------------+-------------+
             | TLS_AES_128_GCM_SHA256       | {0x13,0x01} |
             |                              |             |
             | TLS_AES_256_GCM_SHA384       | {0x13,0x02} |
             |                              |             |
             | TLS_CHACHA20_POLY1305_SHA256 | {0x13,0x03} |
             |                              |             |
             | TLS_AES_128_CCM_SHA256       | {0x13,0x04} |
             |                              |             |
             | TLS_AES_128_CCM_8_SHA256     | {0x13,0x05} |
             +------------------------------+-------------+

RFC 8446 Appendix B.4:
  The corresponding AEAD algorithms AEAD_AES_128_GCM, AEAD_AES_256_GCM,
  and AEAD_AES_128_CCM are defined in [RFC5116].
  AEAD_CHACHA20_POLY1305 is defined in [RFC8439].  AEAD_AES_128_CCM_8
  is defined in [RFC6655].  The corresponding hash algorithms are
  defined in [SHS].
-/
/-- The hash functions TLS 1.3 cipher suites name (Appendix B.4). -/
inductive HashAlg where
  /- RFC text (verbatim):
  RFC 8446 Appendix B.4:
    A symmetric cipher suite defines the pair of the AEAD algorithm and
    hash algorithm to be used with HKDF.  Cipher suite names follow the
    naming convention:

       CipherSuite TLS_AEAD_HASH = VALUE;

       +-----------+------------------------------------------------+
       | Component | Contents                                       |
       +-----------+------------------------------------------------+
       | TLS       | The string "TLS"                               |
       |           |                                                |
       | AEAD      | The AEAD algorithm used for record protection  |
       |           |                                                |
       | HASH      | The hash algorithm used with HKDF              |
       |           |                                                |
       | VALUE     | The two-byte ID assigned for this cipher suite |
       +-----------+------------------------------------------------+
  -/
  | sha256
  /- RFC text (verbatim):
  RFC 8446 Appendix B.4:
    A symmetric cipher suite defines the pair of the AEAD algorithm and
    hash algorithm to be used with HKDF.  Cipher suite names follow the
    naming convention:

       CipherSuite TLS_AEAD_HASH = VALUE;

       +-----------+------------------------------------------------+
       | Component | Contents                                       |
       +-----------+------------------------------------------------+
       | TLS       | The string "TLS"                               |
       |           |                                                |
       | AEAD      | The AEAD algorithm used for record protection  |
       |           |                                                |
       | HASH      | The hash algorithm used with HKDF              |
       |           |                                                |
       | VALUE     | The two-byte ID assigned for this cipher suite |
       +-----------+------------------------------------------------+
  -/
  | sha384
  deriving DecidableEq

/- RFC text (verbatim):
RFC 8446 7.1:
  The Hash function used by Transcript-Hash and HKDF is the cipher
  suite hash algorithm.  Hash.length is its output length in bytes.
  Messages is the concatenation of the indicated handshake messages,
  including the handshake message type and length fields, but not
  including record layer headers.  Note that in some cases a zero-
  length Context (indicated by "") is passed to HKDF-Expand-Label.  The
  labels specified in this document are all ASCII strings and do not
  include a trailing NUL byte.

RFC 8446 4.4.4:
  In previous versions of TLS, the verify_data was always 12 octets
  long.  In TLS 1.3, it is the size of the HMAC output for the Hash
  used for the handshake.
-/
/-- Output length in bytes of each hash (`Hash.length`). -/
def HashAlg.length : HashAlg → Nat
  | .sha256 => 32
  | .sha384 => 48

/- RFC text (verbatim):
RFC 8446 Appendix B.4:
  A symmetric cipher suite defines the pair of the AEAD algorithm and
  hash algorithm to be used with HKDF.  Cipher suite names follow the
  naming convention:

     CipherSuite TLS_AEAD_HASH = VALUE;

     +-----------+------------------------------------------------+
     | Component | Contents                                       |
     +-----------+------------------------------------------------+
     | TLS       | The string "TLS"                               |
     |           |                                                |
     | AEAD      | The AEAD algorithm used for record protection  |
     |           |                                                |
     | HASH      | The hash algorithm used with HKDF              |
     |           |                                                |
     | VALUE     | The two-byte ID assigned for this cipher suite |
     +-----------+------------------------------------------------+

RFC 8446 Appendix B.4:
  This specification defines the following cipher suites for use with
  TLS 1.3.

             +------------------------------+-------------+
             | Description                  | Value       |
             +------------------------------+-------------+
             | TLS_AES_128_GCM_SHA256       | {0x13,0x01} |
             |                              |             |
             | TLS_AES_256_GCM_SHA384       | {0x13,0x02} |
             |                              |             |
             | TLS_CHACHA20_POLY1305_SHA256 | {0x13,0x03} |
             |                              |             |
             | TLS_AES_128_CCM_SHA256       | {0x13,0x04} |
             |                              |             |
             | TLS_AES_128_CCM_8_SHA256     | {0x13,0x05} |
             +------------------------------+-------------+

RFC 8446 Appendix B.4:
  Although TLS 1.3 uses the same cipher suite space as previous
  versions of TLS, TLS 1.3 cipher suites are defined differently, only
  specifying the symmetric ciphers, and cannot be used for TLS 1.2.
  Similarly, cipher suites for TLS 1.2 and lower cannot be used with
  TLS 1.3.
-/
/-- Appendix B.4: the HKDF hash of each TLS 1.3 cipher suite; `none` for
code points that are not TLS 1.3 cipher suites ("cipher suites for TLS 1.2
and lower cannot be used with TLS 1.3"). -/
def suiteHash (s : UInt16) : Option HashAlg :=
  if s = Suite.aes128GcmSha256 then some .sha256
  else if s = Suite.aes256GcmSha384 then some .sha384
  else if s = Suite.chacha20Poly1305Sha256 then some .sha256
  else if s = Suite.aes128CcmSha256 then some .sha256
  else if s = Suite.aes128Ccm8Sha256 then some .sha256
  else none

end Tls
end
