import SshProtoSpec.Tail5

namespace Ssh

/- RFC text (verbatim):
RFC 4252 9:
   The value of 'signature' is a signature with the private host key of
   the following data, in this order:

      string    session identifier
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "hostbased"
      string    public key algorithm for host key
      string    public host key and certificates for client host
      string    client host name expressed as the FQDN in US-ASCII
      string    user name on the client host in ISO-10646 UTF-8 encoding
                 [RFC3629]
-/
/-- RFC 4252 §9: the data signed for "hostbased". -/
def hostbasedSignedData (sid user service alg hostKey hostName clientUser : Bytes) : Bytes :=
  encStr sid ++ [50] ++ encStr user ++ encStr service ++ encStr (nm "hostbased") ++
  encStr alg ++ encStr hostKey ++ encStr hostName ++ encStr clientUser

/-! ## RFC examples and rejection checks

These checks use the literal complete encodings in RFC 4251 section 5,
including each length prefix. The earlier checks also retain the RFC 4253
section 4.2 identification and RFC 4251 section 6 naming examples.
-/

/- RFC text (verbatim):
RFC 4251 5:
      Represents a 32-bit unsigned integer.  Stored as four bytes in the
      order of decreasing significance (network byte order).  For
      example: the value 699921578 (0x29b7f4aa) is stored as 29 b7 f4
      aa.
-/
example : pU32 [0x29, 0xb7, 0xf4, 0xaa] = .ok (699921578, []) := by rfl
/- RFC text (verbatim):
RFC 4251 5:
      Strings are also used to store text.  In that case, US-ASCII is
      used for internal names, and ISO-10646 UTF-8 for text that might
      be displayed to the user.  The terminating null character SHOULD
      NOT normally be stored in the string.  For example: the US-ASCII
      string "testing" is represented as 00 00 00 07 t e s t i n g.  The
      UTF-8 mapping does not alter the encoding of US-ASCII characters.
-/
example : encStr (nm "testing") = [0, 0, 0, 7, 116, 101, 115, 116, 105, 110, 103] ∧
    pStr [0, 0, 0, 7, 116, 101, 115, 116, 105, 110, 103] = .ok (nm "testing", []) := ⟨by decide, rfl⟩
/- RFC text (verbatim):
RFC 4251 5:
         0                  00 00 00 00
-/
example : encMpint 0 = [0, 0, 0, 0] ∧
    pMpint [0, 0, 0, 0] = .ok (0, []) := ⟨by decide, rfl⟩
/- RFC text (verbatim):
RFC 4251 5:
         9a378f9b2e332a7    00 00 00 08 09 a3 78 f9 b2 e3 32 a7
-/
example : encMpint 0x9a378f9b2e332a7 =
      [0, 0, 0, 8, 0x09, 0xa3, 0x78, 0xf9, 0xb2, 0xe3, 0x32, 0xa7] ∧
    pMpint [0, 0, 0, 8, 0x09, 0xa3, 0x78, 0xf9, 0xb2, 0xe3, 0x32, 0xa7] =
      .ok (0x9a378f9b2e332a7, []) := ⟨by decide, rfl⟩
/- RFC text (verbatim):
RFC 4251 5:
         80                 00 00 00 02 00 80
-/
example : encMpint 0x80 = [0, 0, 0, 2, 0, 0x80] ∧
    pMpint [0, 0, 0, 2, 0, 0x80] = .ok (0x80, []) := ⟨by decide, rfl⟩
/- RFC text (verbatim):
RFC 4251 5:
         -1234              00 00 00 02 ed cc
-/
example : encMpint (-0x1234) = [0, 0, 0, 2, 0xed, 0xcc] ∧
    pMpint [0, 0, 0, 2, 0xed, 0xcc] = .ok (-0x1234, []) := ⟨by decide, rfl⟩
/- RFC text (verbatim):
RFC 4251 5:
         -deadbeef          00 00 00 05 ff 21 52 41 11
-/
example : encMpint (-0xdeadbeef) = [0, 0, 0, 5, 0xff, 0x21, 0x52, 0x41, 0x11] ∧
    pMpint [0, 0, 0, 5, 0xff, 0x21, 0x52, 0x41, 0x11] = .ok (-0xdeadbeef, []) := ⟨by decide, rfl⟩
/- RFC text (verbatim):
RFC 4251 5:
       (), the empty name-list    00 00 00 00
-/
example : encNameList [] = [0, 0, 0, 0] ∧
    pNameList [0, 0, 0, 0] = .ok ([], []) := ⟨by decide, rfl⟩
/- RFC text (verbatim):
RFC 4251 5:
       ("zlib")                   00 00 00 04 7a 6c 69 62
-/
example : encNameList [nm "zlib"] = [0, 0, 0, 4, 0x7a, 0x6c, 0x69, 0x62] ∧
    pNameList [0, 0, 0, 4, 0x7a, 0x6c, 0x69, 0x62] = .ok ([nm "zlib"], []) := ⟨by decide, rfl⟩
/- RFC text (verbatim):
RFC 4251 5:
       ("zlib,none")              00 00 00 09 7a 6c 69 62 2c 6e 6f 6e 65
-/
example : encNameList [nm "zlib", nm "none"] =
      [0, 0, 0, 9, 0x7a, 0x6c, 0x69, 0x62, 0x2c, 0x6e, 0x6f, 0x6e, 0x65] ∧
    pNameList [0, 0, 0, 9, 0x7a, 0x6c, 0x69, 0x62, 0x2c, 0x6e, 0x6f, 0x6e, 0x65] =
      .ok ([nm "zlib", nm "none"], []) := ⟨by decide, rfl⟩

/- RFC text (verbatim):
RFC 4254 5.2:
   Data transfer is done with messages of the following type.
-/
/-- RFCs 4252, 4253 and 4254 section 3 use foo and bar as channel-data examples.
The recipient value here is a fixture; the RFC supplies no channel number. -/
example : encodeMsg (.channelData 7 (nm "foo")) =
      [94, 0, 0, 0, 7, 0, 0, 0, 3, 102, 111, 111] ∧
    decodeMsg { kex := none, auth := .other } [94, 0, 0, 0, 7, 0, 0, 0, 3, 102, 111, 111] =
      .ok (.channelData 7 (nm "foo")) ∧
    encodeMsg (.channelData 7 (nm "bar")) =
      [94, 0, 0, 0, 7, 0, 0, 0, 3, 98, 97, 114] ∧
    decodeMsg { kex := none, auth := .other } [94, 0, 0, 0, 7, 0, 0, 0, 3, 98, 97, 114] =
      .ok (.channelData 7 (nm "bar")) := ⟨by decide, rfl, by decide, rfl⟩

/- RFC text (verbatim):
RFC 4251 5:
      Arbitrary length binary string.  Strings are allowed to contain
      arbitrary binary data, including null characters and 8-bit
      characters.  They are stored as a uint32 containing its length
      (number of bytes that follow) and zero (= empty string) or more
      bytes that are the value of the string.  Terminating null
      characters are not used.

      Strings are also used to store text.  In that case, US-ASCII is
      used for internal names, and ISO-10646 UTF-8 for text that might
      be displayed to the user.  The terminating null character SHOULD
      NOT normally be stored in the string.  For example: the US-ASCII
      string "testing" is represented as 00 00 00 07 t e s t i n g.  The
      UTF-8 mapping does not alter the encoding of US-ASCII characters.

      Represents multiple precision integers in two's complement format,
      stored as a string, 8 bits per byte, MSB first.  Negative numbers
      have the value 1 as the most significant bit of the first byte of
      the data partition.  If the most significant bit would be set for
      a positive number, the number MUST be preceded by a zero byte.
      Unnecessary leading bytes with the value 0 or 255 MUST NOT be
      included.  The value zero MUST be stored as a string with zero
      bytes of data.

      By convention, a number that is used in modular computations in
      Z_n SHOULD be represented in the range 0 <= x < n.

      A string containing a comma-separated list of names.  A name-list
      is represented as a uint32 containing its length (number of bytes
      that follow) followed by a comma-separated list of zero or more
      names.  A name MUST have a non-zero length, and it MUST NOT
      contain a comma (",").  As this is a list of names, all of the
      elements contained are names and MUST be in US-ASCII.  Context may
      impose additional restrictions on the names.  For example, the
      names in a name-list may have to be a list of valid algorithm
      identifiers (see Section 6 below), or a list of [RFC3066] language
      tags.  The order of the names in a name-list may or may not be
      significant.  Again, this depends on the context in which the list
      is used.  Terminating null characters MUST NOT be used, neither
      for the individual names, nor for the list as a whole.
-/
/-- Truncated fields, redundant mpint signs, empty/non-ASCII/null-terminated
list names, trailing fixed-message bytes and empty payloads are rejected. -/
example : pStr [0, 0, 0, 2, 65] = .error .truncated ∧
    pMpint [0, 0, 0, 1, 0] = .error .mpintNotMinimal ∧
    pMpint [0, 0, 0, 2, 0, 0x7f] = .error .mpintNotMinimal ∧
    pMpint [0, 0, 0, 2, 0xff, 0x80] = .error .mpintNotMinimal ∧
    pNameList [0, 0, 0, 2, 97, 44] = .error .badNameList ∧
    pNameList [0, 0, 0, 1, 128] = .error .badNameList ∧
    pNameList [0, 0, 0, 2, 97, 0] = .error .badNameList ∧
    decodeMsg { kex := none, auth := .other } [21, 0] = .error .trailing ∧
    decodeMsg { kex := none, auth := .other } [] = .error .emptyPayload :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/- RFC text (verbatim):
RFC 4251 5:
      A boolean value is stored as a single byte.  The value 0
      represents FALSE, and the value 1 represents TRUE.  All non-zero
      values MUST be interpreted as TRUE; however, applications MUST NOT
      store values other than 0 and 1.
-/
example : pBool [0] = .ok (false, []) ∧ pBool [255] = .ok (true, []) := ⟨rfl, rfl⟩

/- RFC text (verbatim):
RFC 4251 6:
   o  Names that do not contain an at-sign ("@") are reserved to be
      assigned by IETF CONSENSUS.  Examples include "3des-cbc", "sha-1",
      "hmac-sha1", and "zlib" (the doublequotes are not part of the
      name).  Names of this format are only valid if they are first
      registered with the IANA.  Registered names MUST NOT contain an
      at-sign ("@"), comma (","), whitespace, control characters (ASCII
      codes 32 or less), or the ASCII code 127 (DEL).  Names are case-
      sensitive, and MUST NOT be longer than 64 characters.
-/
/-- RFC 4251 section 6 also illustrates these registered spellings; this
checks their syntax, not the administrative fact of registration. -/
example : validAlgName (nm "sha-1") = true ∧ validAlgName (nm "hmac-sha1") = true ∧
    validAlgName (nm "zlib") = true := by decide

/- RFC text (verbatim):
RFC 4252 5:
   The following 'method name' values are defined.

      "publickey"             REQUIRED
      "password"              OPTIONAL
      "hostbased"             OPTIONAL
      "none"                  NOT RECOMMENDED

RFC 4252 7:
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name in ISO-10646 UTF-8 encoding [RFC3629]
      string    service name in US-ASCII
      string    "publickey"
      boolean   FALSE
      string    public key algorithm name
      string    public key blob

      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "publickey"
      boolean   TRUE
      string    public key algorithm name
      string    public key to be used for authentication
      string    signature

RFC 4252 8:
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "password"
      boolean   FALSE
      string    plaintext password in ISO-10646 UTF-8 encoding [RFC3629]

      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "password"
      boolean   TRUE
      string    plaintext old password in ISO-10646 UTF-8 encoding
                 [RFC3629]
      string    plaintext new password in ISO-10646 UTF-8 encoding
                 [RFC3629]

RFC 4252 9:
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "hostbased"
      string    public key algorithm for host key
      string    public host key and certificates for client host
      string    client host name expressed as the FQDN in US-ASCII
      string    user name on the client host in ISO-10646 UTF-8 encoding
                 [RFC3629]
      string    signature
-/
def methodName : AuthMethod → Bytes
  | .methodNone => nm "none"
  | .publickeyQuery .. | .publickeySigned .. => nm "publickey"
  | .password _ | .passwordChange .. => nm "password"
  | .hostbased .. => nm "hostbased"
  | .other n _ => n

/- RFC text (verbatim):
RFC 4254 4:
      byte      SSH_MSG_GLOBAL_REQUEST
      string    request name in US-ASCII only
      boolean   want reply
      ....      request-specific data follows

      byte      SSH_MSG_REQUEST_SUCCESS
      ....     response specific data

      byte      SSH_MSG_REQUEST_FAILURE

RFC 4254 5.1:
      byte      SSH_MSG_CHANNEL_OPEN
      string    channel type in US-ASCII only
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      ....      channel type specific data follows

      byte      SSH_MSG_CHANNEL_OPEN_CONFIRMATION
      uint32    recipient channel
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      ....      channel type specific data follows

      byte      SSH_MSG_CHANNEL_OPEN_FAILURE
      uint32    recipient channel
      uint32    reason code
      string    description in ISO-10646 UTF-8 encoding [RFC3629]
      string    language tag [RFC3066]

RFC 4254 5.2:
      byte      SSH_MSG_CHANNEL_WINDOW_ADJUST
      uint32    recipient channel
      uint32    bytes to add

      byte      SSH_MSG_CHANNEL_EXTENDED_DATA
      uint32    recipient channel
      uint32    data_type_code
      string    data

RFC 4254 5.3:
      byte      SSH_MSG_CHANNEL_EOF
      uint32    recipient channel

      byte      SSH_MSG_CHANNEL_CLOSE
      uint32    recipient channel

RFC 4254 5.4:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    request type in US-ASCII characters only
      boolean   want reply
      ....      type-specific data follows

      byte      SSH_MSG_CHANNEL_SUCCESS
      uint32    recipient channel
      byte      SSH_MSG_CHANNEL_FAILURE
      uint32    recipient channel

RFC 4254 5.2:
   Data transfer is done with messages of the following type.
-/
/-- The recipient channel a message names. -/
def chanRecipient : Msg → Option UInt32
  | .channelOpenConfirmation r .. => some r
  | .channelOpenFailure r .. => some r
  | .channelWindowAdjust r _ => some r
  | .channelData r _ => some r
  | .channelExtendedData r .. => some r
  | .channelEof r => some r
  | .channelClose r => some r
  | .channelRequest r .. => some r
  | .channelSuccess r => some r
  | .channelFailure r => some r
  | _ => none

/-! ## Packets: the padding, and checks

RFC 4253 §6 constrains the padding of a sent packet only by its length.
The stream-level rules (key epochs, compression, one cipher stream per
epoch) are `DirectionWire` and its uses in `SshConnection`. -/

/- States no RFC rule: a lemma about `unencryptedPacket`, the packet format quoted above it. -/
/-- The length of a framed packet depends on the payload and on the padding
only through its length. -/
theorem unencryptedPacket_length (payload p q : Bytes) (h : p.length = q.length) :
    (unencryptedPacket payload p).length = (unencryptedPacket payload q).length := by
  simp [unencryptedPacket, h]

/- RFC text (verbatim):
RFC 4253 6:
      random padding
         Arbitrary-length padding, such that the total length of
         (packet_length || padding_length || payload || random padding)
         is a multiple of the cipher block size or 8, whichever is
         larger.  There MUST be at least four bytes of padding.  The
         padding SHOULD consist of random bytes.  The maximum amount of
         padding is 255 bytes.
-/
/-- §6: the padding of a sent packet is constrained only by its length, so
any pool of at least 255 bytes holds a padding that frames a payload some
packet carries, given a MAC of fixed length. -/
theorem sendPacket_pool {f : Framing} (hmac : ∀ s u, (f.mac s u).length = f.macLen)
    {peerMax seq : Nat} {payload unenc mac : Bytes}
    (h : SendPacket f peerMax seq payload unenc mac) (pool : Bytes) (hp : 255 ≤ pool.length) :
    ∃ n, SendPacket f peerMax seq payload (unencryptedPacket payload (pool.take n))
      (f.mac seq (unencryptedPacket payload (pool.take n))) := by
  obtain ⟨padding, h4, h255, halign, hmin, hfit, hu, hm, hml, hmax⟩ := h
  have hlen : (pool.take padding.length).length = padding.length := by
    simp only [List.length_take]
    omega
  refine ⟨padding.length, pool.take padding.length, ?_, ?_, ?_, ?_, ?_, rfl, rfl, hmac _ _, ?_⟩
  · omega
  · omega
  · rw [hlen]; exact halign
  · rw [hlen]; exact hmin
  · rw [hlen]; exact hfit
  · rw [unencryptedPacket_length payload _ padding hlen, hmac, ← hml, ← hu]
    exact hmax

/-! ### Checks

RFC 4251 §5 and RFC 4254 §3: the channel data "foo" received in any
context without a channel type is accepted as that message. The recipient
is a fixture. A NEWKEYS payload framed before the first key exchange
(§6, §6.4: block 8, no MAC) with ten padding bytes is a packet a sender may
emit; the padding length is a fixture. -/

/- RFC text (verbatim):
RFC 4254 5.2:
   Data transfer is done with messages of the following type.
-/
example : RecvAllowed { kex := none, auth := .other } [94, 0, 0, 0, 7, 0, 0, 0, 3, 102, 111, 111]
    (.accept (.channelData 7 (nm "foo"))) := rfl

/- RFC text (verbatim):
RFC 4253 6:
      random padding
         Arbitrary-length padding, such that the total length of
         (packet_length || padding_length || payload || random padding)
         is a multiple of the cipher block size or 8, whichever is
         larger.  There MUST be at least four bytes of padding.  The
         padding SHOULD consist of random bytes.  The maximum amount of
         padding is 255 bytes.

      mac
         Message Authentication Code.  If message authentication has
         been negotiated, this field contains the MAC bytes.  Initially,
         the MAC algorithm MUST be "none".
-/
example : SendPacket Framing.initial 35000 0 [21]
    (unencryptedPacket [21] (List.replicate 10 0)) [] :=
  ⟨List.replicate 10 0, by decide, by decide, by decide, by decide, by decide, rfl, rfl, rfl,
    by decide⟩


end Ssh
