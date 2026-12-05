import Tls.Spec.Presentation

section
namespace Tls

/-! §4.2.9 `PskKeyExchangeMode`. -/
namespace PskMode
/- RFC text (verbatim):
RFC 8446 4.2.9:
  enum { psk_ke(0), psk_dhe_ke(1), (255) } PskKeyExchangeMode;

RFC 8446 4.2.9:
  psk_ke:  PSK-only key establishment.  In this mode, the server
     MUST NOT supply a "key_share" value.
-/
def pskKe : UInt8 := 0
/- RFC text (verbatim):
RFC 8446 4.2.9:
  enum { psk_ke(0), psk_dhe_ke(1), (255) } PskKeyExchangeMode;

RFC 8446 4.2.9:
  psk_dhe_ke:  PSK with (EC)DHE key establishment.  In this mode, the
     client and server MUST supply "key_share" values as described in
     Section 4.2.8.
-/
def pskDheKe : UInt8 := 1
end PskMode

/-! §4.6.3 `KeyUpdateRequest`. -/
namespace KeyUpdateRequest
/- RFC text (verbatim):
RFC 8446 4.6.3:
  enum {
      update_not_requested(0), update_requested(1), (255)
  } KeyUpdateRequest;
-/
def updateNotRequested : UInt8 := 0
/- RFC text (verbatim):
RFC 8446 4.6.3:
  enum {
      update_not_requested(0), update_requested(1), (255)
  } KeyUpdateRequest;
-/
def updateRequested : UInt8 := 1
end KeyUpdateRequest

/-! RFC 8701 §2 GREASE values. -/
namespace Grease
/- RFC text (verbatim):
RFC 8701 2:
  The following values are reserved as GREASE values for cipher suites
  and Application-Layer Protocol Negotiation (ALPN) [RFC7301]
  identifiers:

     {0x0A,0x0A}

     {0x1A,0x1A}

     {0x2A,0x2A}

     {0x3A,0x3A}

     {0x4A,0x4A}

     {0x5A,0x5A}

     {0x6A,0x6A}

     {0x7A,0x7A}

     {0x8A,0x8A}

     {0x9A,0x9A}

     {0xAA,0xAA}

     {0xBA,0xBA}

     {0xCA,0xCA}

     {0xDA,0xDA}

     {0xEA,0xEA}

     {0xFA,0xFA}

RFC 8701 2:
  The following values are reserved as GREASE values for extensions,
  named groups, signature algorithms, and versions:

     0x0A0A

     0x1A1A

     0x2A2A

     0x3A3A

     0x4A4A

     0x5A5A

     0x6A6A

     0x7A7A

     0x8A8A

     0x9A9A

     0xAAAA

     0xBABA

     0xCACA

     0xDADA

     0xEAEA

     0xFAFA
-/
/-- RFC 8701 §2: "The following values are reserved as GREASE values for
extensions, named groups, signature algorithms, and versions". The values
reserved "for cipher suites and Application-Layer Protocol Negotiation
(ALPN) identifiers", {0x0A,0x0A} to {0xFA,0xFA}, are the same two octets. -/
def values : List UInt16 :=
  [0x0A0A, 0x1A1A, 0x2A2A, 0x3A3A, 0x4A4A, 0x5A5A, 0x6A6A, 0x7A7A,
   0x8A8A, 0x9A9A, 0xAAAA, 0xBABA, 0xCACA, 0xDADA, 0xEAEA, 0xFAFA]
/- RFC text (verbatim):
RFC 8701 2:
  The following values are reserved as GREASE values for
  PskKeyExchangeModes:

     0x0B

     0x2A

     0x49

     0x68

     0x87

     0xA6

     0xC5

     0xE4
-/
/-- RFC 8701 §2: "The following values are reserved as GREASE values for
PskKeyExchangeModes". -/
def pskModes : List UInt8 := [0x0B, 0x2A, 0x49, 0x68, 0x87, 0xA6, 0xC5, 0xE4]
end Grease

/- RFC text (verbatim):
RFC 8701 2:
  The following values are reserved as GREASE values for cipher suites
  and Application-Layer Protocol Negotiation (ALPN) [RFC7301]
  identifiers:

     {0x0A,0x0A}

     {0x1A,0x1A}

     {0x2A,0x2A}

     {0x3A,0x3A}

     {0x4A,0x4A}

     {0x5A,0x5A}

     {0x6A,0x6A}

     {0x7A,0x7A}

     {0x8A,0x8A}

     {0x9A,0x9A}

     {0xAA,0xAA}

     {0xBA,0xBA}

     {0xCA,0xCA}

     {0xDA,0xDA}

     {0xEA,0xEA}

     {0xFA,0xFA}

RFC 8701 2:
  The following values are reserved as GREASE values for extensions,
  named groups, signature algorithms, and versions:

     0x0A0A

     0x1A1A

     0x2A2A

     0x3A3A

     0x4A4A

     0x5A5A

     0x6A6A

     0x7A7A

     0x8A8A

     0x9A9A

     0xAAAA

     0xBABA

     0xCACA

     0xDADA

     0xEAEA

     0xFAFA
-/
/-- RFC 8701 §2: a GREASE cipher suite, extension type, named group,
signature scheme or version. -/
def IsGrease (v : UInt16) : Prop := v ∈ Grease.values

/- No RFC rule: decidability instance -/
instance (v : UInt16) : Decidable (IsGrease v) := by unfold IsGrease; infer_instance

/- RFC text (verbatim):
RFC 8701 2:
  The following values are reserved as GREASE values for
  PskKeyExchangeModes:

     0x0B

     0x2A

     0x49

     0x68

     0x87

     0xA6

     0xC5

     0xE4
-/
/-- RFC 8701 §2: a GREASE PskKeyExchangeMode. -/
def IsGreasePskMode (m : UInt8) : Prop := m ∈ Grease.pskModes

/- No RFC rule: decidability instance -/
instance (m : UInt8) : Decidable (IsGreasePskMode m) := by unfold IsGreasePskMode; infer_instance

/- RFC text (verbatim):
RFC 8701 2:
  The following values are reserved as GREASE values for cipher suites
  and Application-Layer Protocol Negotiation (ALPN) [RFC7301]
  identifiers:

     {0x0A,0x0A}

     {0x1A,0x1A}

     {0x2A,0x2A}

     {0x3A,0x3A}

     {0x4A,0x4A}

     {0x5A,0x5A}

     {0x6A,0x6A}

     {0x7A,0x7A}

     {0x8A,0x8A}

     {0x9A,0x9A}

     {0xAA,0xAA}

     {0xBA,0xBA}

     {0xCA,0xCA}

     {0xDA,0xDA}

     {0xEA,0xEA}

     {0xFA,0xFA}
-/
/-- RFC 8701 §2: a GREASE ALPN identifier, one of the two-octet strings
{0x0A,0x0A} to {0xFA,0xFA}. -/
def IsGreaseAlpn (n : Bytes) : Prop := ∃ v ∈ Grease.values, n = u16 v

/- No RFC rule: decidability instance -/
instance (n : Bytes) : Decidable (IsGreaseAlpn n) := by unfold IsGreaseAlpn; infer_instance

/- RFC text (verbatim):
RFC 8446 4.1.3:
  For reasons of backward compatibility with middleboxes (see
  Appendix D.4), the HelloRetryRequest message uses the same structure
  as the ServerHello, but with Random set to the special value of the
  SHA-256 of "HelloRetryRequest":

    CF 21 AD 74 E5 9A 61 11 BE 1D 8C 02 1E 65 B8 91
    C2 A2 11 16 7A BB 8C 5E 07 9E 09 E2 C8 A8 33 9C

  Upon receiving a message with type server_hello, implementations MUST
  first examine the Random value and, if it matches this value, process
  it as described in Section 4.1.4).
-/
/-- §4.1.3: the Random of a HelloRetryRequest, SHA-256 of
"HelloRetryRequest". -/
def helloRetryRequestRandom : Bytes :=
  [0xCF, 0x21, 0xAD, 0x74, 0xE5, 0x9A, 0x61, 0x11, 0xBE, 0x1D, 0x8C, 0x02,
   0x1E, 0x65, 0xB8, 0x91, 0xC2, 0xA2, 0x11, 0x16, 0x7A, 0xBB, 0x8C, 0x5E,
   0x07, 0x9E, 0x09, 0xE2, 0xC8, 0xA8, 0x33, 0x9C]

/- RFC text (verbatim):
RFC 8446 4.1.3:
  TLS 1.3 has a downgrade protection mechanism embedded in the server's
  random value.  TLS 1.3 servers which negotiate TLS 1.2 or below in
  response to a ClientHello MUST set the last 8 bytes of their Random
  value specially in their ServerHello.

RFC 8446 4.1.3:
  If negotiating TLS 1.2, TLS 1.3 servers MUST set the last 8 bytes of
  their Random value to the bytes:

RFC 8446 4.1.3:
  44 4F 57 4E 47 52 44 01

RFC 8446 4.1.3:
  If negotiating TLS 1.1 or below, TLS 1.3 servers MUST, and TLS 1.2
  servers SHOULD, set the last 8 bytes of their ServerHello.Random
  value to the bytes:

RFC 8446 4.1.3:
  44 4F 57 4E 47 52 44 00

RFC 8446 4.1.3:
  TLS 1.3 clients receiving a ServerHello indicating TLS 1.2 or below
  MUST check that the last 8 bytes are not equal to either of these
  values.  TLS 1.2 clients SHOULD also check that the last 8 bytes are
  not equal to the second value if the ServerHello indicates TLS 1.1 or
  below.  If a match is found, the client MUST abort the handshake with
  an "illegal_parameter" alert.  This mechanism provides limited
  protection against downgrade attacks over and above what is provided
  by the Finished exchange: because the ServerKeyExchange, a message
  present in TLS 1.2 and below, includes a signature over both random
  values, it is not possible for an active attacker to modify the
  random values without detection as long as ephemeral ciphers are
  used.  It does not provide downgrade protection when static RSA
  is used.
-/
/-- §4.1.3: last 8 bytes of ServerHello.random when negotiating TLS 1.2. -/
def downgradeTls12 : Bytes := [0x44, 0x4F, 0x57, 0x4E, 0x47, 0x52, 0x44, 0x01]
/- RFC text (verbatim):
RFC 8446 4.1.3:
  TLS 1.3 has a downgrade protection mechanism embedded in the server's
  random value.  TLS 1.3 servers which negotiate TLS 1.2 or below in
  response to a ClientHello MUST set the last 8 bytes of their Random
  value specially in their ServerHello.

RFC 8446 4.1.3:
  If negotiating TLS 1.2, TLS 1.3 servers MUST set the last 8 bytes of
  their Random value to the bytes:

RFC 8446 4.1.3:
  44 4F 57 4E 47 52 44 01

RFC 8446 4.1.3:
  If negotiating TLS 1.1 or below, TLS 1.3 servers MUST, and TLS 1.2
  servers SHOULD, set the last 8 bytes of their ServerHello.Random
  value to the bytes:

RFC 8446 4.1.3:
  44 4F 57 4E 47 52 44 00

RFC 8446 4.1.3:
  TLS 1.3 clients receiving a ServerHello indicating TLS 1.2 or below
  MUST check that the last 8 bytes are not equal to either of these
  values.  TLS 1.2 clients SHOULD also check that the last 8 bytes are
  not equal to the second value if the ServerHello indicates TLS 1.1 or
  below.  If a match is found, the client MUST abort the handshake with
  an "illegal_parameter" alert.  This mechanism provides limited
  protection against downgrade attacks over and above what is provided
  by the Finished exchange: because the ServerKeyExchange, a message
  present in TLS 1.2 and below, includes a signature over both random
  values, it is not possible for an active attacker to modify the
  random values without detection as long as ephemeral ciphers are
  used.  It does not provide downgrade protection when static RSA
  is used.
-/
/-- §4.1.3: last 8 bytes when negotiating TLS 1.1 or below. -/
def downgradeTls11 : Bytes := [0x44, 0x4F, 0x57, 0x4E, 0x47, 0x52, 0x44, 0x00]

end Tls
end
