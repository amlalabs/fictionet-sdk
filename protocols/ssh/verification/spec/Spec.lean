/-
# SSH protocol specification (RFC 4251 §5-7, RFC 4253, RFC 4252, RFC 4254)

This file states the SSH wire format and its rules in Lean, written from the
RFC text alone. It imports no implementation and no translation. It is meant
to judge an implementation afterwards.

How the spec is organised

* Every message has a decoder (`decodeMsg`): exactly which payloads are valid
  messages, what each one means (a typed `Msg` value, every field), and which
  payloads are rejected and with which `DecodeError`.
* Every message has an encoder (`encodeMsg`) and a sender rule
  (`Msg.SendValid`): every MUST / MUST NOT the RFCs place on a sender. A
  sender's output must be `encodeMsg m` for an `m` that satisfies the rule.
* Where the RFC leaves a choice, the spec states the set of allowed choices as
  a relation: packet padding (`SendPacket`), the receiver's packet-size limit
  (`RecvLimits`), whether a receiver rejects content that breaks a sender rule
  (`RecvAllowed`), which error a receiver reports when several rules fail
  (`PacketRejects`), how identification lines end (`IdentMode`), zlib
  output (`Prims.zlibOk`), and the server's replies to authentication
  requests (`MethodReplyAllowed`, `ServerAuthStep`).
* Each direction's wire bytes are stated in full (`DirectionWire`): packets,
  compression, MAC and encryption per key epoch, with the algorithms and keys
  that each key exchange produces (`epochAt`, §6.2-§6.4, §7.2, §7.3).
* Protocol rules that span several messages (key-exchange windows,
  re-exchange, guessed packets, DISCONNECT, UNIMPLEMENTED replies, service
  requests, authentication sequences, global and channel request replies,
  channel windows, channel close) are stated over message sequences or over a
  party's local trace (`Trace`: what it sent and received, in its own order,
  and how it handled each received message). Rules that say a party "will
  respond" are stated as: when the party can only wait for input (`Idle`),
  every reply it owes has been sent.

Scope: what a stock SSH client or server uses from the assigned RFCs.

* RFC 4251 §5 data types (byte, boolean, uint32, uint64, string, mpint,
  name-list), §6 algorithm and method naming, §7 message number ranges.
* RFC 4253 §4.2 version exchange, §5.1 "1.99", §6 binary packet protocol,
  §6.1 size limits, §6.4 sequence numbers and MAC input, §6.6 ssh-dss /
  ssh-rsa key and signature blobs, §7 key exchange (KEXINIT, negotiation,
  guessed packets, messages allowed during kex), §7.2 key derivation, §7.3
  NEWKEYS, §8 Diffie-Hellman (KEXDH_INIT, KEXDH_REPLY, exchange hash, value
  ranges, groups 1 and 14), §9 re-exchange, §10 service request, §11
  DISCONNECT / IGNORE / DEBUG / UNIMPLEMENTED, §12 numbers.
* RFC 4252 §4-9: USERAUTH_REQUEST with "none", "publickey", "password",
  "hostbased" and unknown methods, FAILURE, SUCCESS, BANNER, PK_OK,
  PASSWD_CHANGEREQ, signed data, server reply rules, message number rules.
* RFC 4254 §4-9: global requests (tcpip-forward, cancel-tcpip-forward),
  replies and their order, channel open (session, x11, forwarded-tcpip,
  direct-tcpip) / confirmation / failure with reason codes, window adjust,
  data, extended data, EOF, CLOSE, channel requests (pty-req, x11-req, env,
  shell, exec, subsystem, window-change, xon-xoff, signal, exit-status,
  exit-signal), terminal-mode encoding, window and close rules.

Left out, each with its reason

* The block functions of DES, Blowfish, Twofish, AES, Serpent, IDEA and
  CAST-128, the ARCFOUR key stream, SHA-1 and MD5, and the DEFLATE / zlib
  stream format. They are defined by FIPS 46-3, FIPS 197, RFC 2144, FIPS
  180-2, RFC 1321 and RFC 1950/1951 (and the cipher papers RFC 4253 cites),
  not by the SSH RFCs, and are parameters (`Prims`). Every rule that RFC 4253
  itself states about them is in the spec: key lengths, block sizes and IV
  lengths (§6.3), the three-key EDE split of 3des-cbc with outer CBC chaining,
  CBC chaining across packets, the HMAC construction of RFC 2104 that §6.4
  names, digest and key lengths and the "-96" truncation (§6.4), which derived
  key (A-F) feeds which direction's IV, cipher and MAC (§7.2), the epoch
  switch at NEWKEYS (§7.3), and the zlib framing rules (§6.2: payload only,
  per direction, fresh context after each key exchange, partial flush at the
  end of each packet; §6.1: the 32768-byte limit is on the uncompressed
  payload).
* The signature mathematics (RSASSA-PKCS1-v1_5, DSS). They are defined by
  RFC 3447 / FIPS 186-2 and are parameters (`Prims.rsaVerify`,
  `Prims.dssVerify`). What is signed (H), with which key (K_S), in which blob
  format (§6.6), and the exact bytes hashed, are stated.
* pgp-sign-rsa / pgp-sign-dss key and signature contents (RFC 4253 §6.6): the
  OpenPGP format of RFC 2440, outside the assigned RFCs. The outer format
  identifier is stated; the contents and their verification are a parameter
  (`Prims.pgpVerify`).
* SSH 1.x compatibility mode (RFC 4253 §5.1 server side, §5.2): it reverts to
  the undocumented SSH-1 protocol, which this stack never speaks. The client
  rule of §5.1 (treat "1.99" as "2.0") is included.
* IANA registration of names (RFC 4251 §6: names without "@" "are only valid
  if they are first registered with the IANA"): registry membership is not a
  property of the bytes. Unregistered names never match in negotiation.
* Timeouts and attempt limits (RFC 4252 §4) and re-keying intervals (RFC 4253
  §9): SHOULD-level and time-based, not message rules.
* Algorithms and extensions from other RFCs that stock clients also use
  (curve25519-sha256 RFC 8731, ssh-ed25519 RFC 8709, rsa-sha2-* RFC 8332,
  ext-info RFC 8308, keyboard-interactive RFC 4256, OpenSSH vendor
  extensions): outside the assigned RFC set. They pass through this spec's
  generic layer and each needs its own spec: algorithm names in KEXINIT,
  unknown auth methods (`AuthMethod.other`, with method-specific replies
  60-79), unknown global and channel requests and channel types, and
  extension messages (`Msg.unrecognized`: a number with no meaning in the
  current context, such as 30-49 outside a DH exchange or 7 for ext-info).
  This spec allows such messages to be sent (`Msg.SendValid`) and fixes only
  their framing; their content is the extension's. Packets under algorithms
  not defined in RFC 4253 have no wire form in this spec (`epochAt` is
  `none`).

Readings of the RFC text that the spec fixes (each is cited where it is used)

* A fixed-format message is exactly its listed fields: bytes after the last
  field are `DecodeError.trailing`. Messages whose format ends in "...."
  (type-specific data) keep those bytes as data.
* The KEXINIT reserved uint32 is "0 (reserved for future extension)": a sender
  MUST send 0; a receiver accepts any value and keeps it.
* Message number 0 lies outside the allocated range 1-255 (RFC 4251 §7); it is
  treated like any unrecognized number (RFC 4253 §11.4: UNIMPLEMENTED).
* The empty language tag is allowed in language-tag fields: RFC 4253 §7.1 and
  RFC 4251 §5 use the empty name-list for "no language preference".
-/

namespace Ssh

/-! ## Bytes -/

/-- RFC 4251 §5 "byte": an arbitrary 8-bit value. -/
abbrev Bytes := List UInt8

/-- The US-ASCII bytes of a string literal (used for names and fixed strings;
every literal passed is US-ASCII, where each character is one byte). -/
def nm (s : String) : Bytes := s.toList.map (fun c => UInt8.ofNat c.toNat)

/-- Big-endian, `k` bytes, of `n mod 256^k` ("network byte order", RFC 4251 §5). -/
def beNat : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n / 256 ^ k % 256) :: beNat k n

/-- The value of a big-endian byte string. -/
def beVal (d : Bytes) : Nat := d.foldl (fun a b => a * 256 + b.toNat) 0

/-- Split at every occurrence of `sep`. -/
def splitOnByte (sep : UInt8) : Bytes → List Bytes
  | [] => [[]]
  | b :: r =>
    if b = sep then [] :: splitOnByte sep r
    else match splitOnByte sep r with
      | [] => [[b]]
      | x :: xs => (b :: x) :: xs

/-- Join with a separator byte. -/
def joinWith (sep : UInt8) : List Bytes → Bytes
  | [] => []
  | [x] => x
  | x :: xs => x ++ [sep] ++ joinWith sep xs

/-! ## Character classes -/

/-- US-ASCII: bytes 0-127 (RFC 4251 §5 name-list, RFC 4252 §5 names). -/
def isAscii (b : UInt8) : Bool := b < 128

/-- Printable US-ASCII with no whitespace and no control characters:
bytes 33-126. RFC 4251 §6 forbids "whitespace, control characters (ASCII codes
32 or less), or the ASCII code 127 (DEL)". RFC 4253 §4.2 uses "printable
US-ASCII characters, with the exception of whitespace characters" for the
version strings. -/
def isVisible (b : UInt8) : Bool := 33 ≤ b && b ≤ 126

def isAlpha (b : UInt8) : Bool := (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)
def isDigit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57
def isHexDigit (b : UInt8) : Bool :=
  isDigit b || (65 ≤ b && b ≤ 70) || (97 ≤ b && b ≤ 102)

/-- ISO-10646 UTF-8 as defined by RFC 3629 §4 (the ABNF `UTF8-octets`). The
SSH RFCs require UTF-8 for every human-readable string. -/
def utf8Tail (b : UInt8) : Bool := 0x80 ≤ b && b ≤ 0xBF

def validUtf8 : Bytes → Bool
  | [] => true
  | b :: r =>
    if b ≤ 0x7F then validUtf8 r
    else if 0xC2 ≤ b && b ≤ 0xDF then
      match r with
      | c :: r' => utf8Tail c && validUtf8 r'
      | _ => false
    else if b = 0xE0 then
      match r with
      | c :: d :: r' => (0xA0 ≤ c && c ≤ 0xBF) && utf8Tail d && validUtf8 r'
      | _ => false
    else if (0xE1 ≤ b && b ≤ 0xEC) || (0xEE ≤ b && b ≤ 0xEF) then
      match r with
      | c :: d :: r' => utf8Tail c && utf8Tail d && validUtf8 r'
      | _ => false
    else if b = 0xED then
      match r with
      | c :: d :: r' => (0x80 ≤ c && c ≤ 0x9F) && utf8Tail d && validUtf8 r'
      | _ => false
    else if b = 0xF0 then
      match r with
      | c :: d :: e :: r' =>
        (0x90 ≤ c && c ≤ 0xBF) && utf8Tail d && utf8Tail e && validUtf8 r'
      | _ => false
    else if 0xF1 ≤ b && b ≤ 0xF3 then
      match r with
      | c :: d :: e :: r' => utf8Tail c && utf8Tail d && utf8Tail e && validUtf8 r'
      | _ => false
    else if b = 0xF4 then
      match r with
      | c :: d :: e :: r' =>
        (0x80 ≤ c && c ≤ 0x8F) && utf8Tail d && utf8Tail e && validUtf8 r'
      | _ => false
    else false

/-- A language tag, RFC 3066 §2.1:
`Language-Tag = Primary-subtag *( "-" Subtag )`,
`Primary-subtag = 1*8ALPHA`, `Subtag = 1*8(ALPHA / DIGIT)`.
The empty string (no language) is also accepted; see the header. -/
def validLangTag (t : Bytes) : Bool :=
  t.isEmpty ||
  match splitOnByte 45 t with
  | [] => false
  | p :: subs =>
    (1 ≤ p.length && p.length ≤ 8 && p.all isAlpha) &&
    subs.all (fun s => 1 ≤ s.length && s.length ≤ 8 && s.all (fun b => isAlpha b || isDigit b))

/-- A fully qualified domain name in the preferred syntax of RFC 1034 §3.5:
labels of 1-63 letters, digits and hyphens, starting with a letter and ending
with a letter or digit, separated by dots. Used for the part after "@" in
RFC 4251 §6 names. -/
def validLabel (l : Bytes) : Bool :=
  1 ≤ l.length && l.length ≤ 63 &&
  (match l.head? with | some c => isAlpha c | none => false) &&
  (match l.getLast? with | some c => isAlpha c || isDigit c | none => false) &&
  l.all (fun b => isAlpha b || isDigit b || b = 45)

def validFqdn (d : Bytes) : Bool := (splitOnByte 46 d).all validLabel

/-- A host name label, RFC 1123 §2.1: as RFC 1034 §3.5, except that "the
restriction on the first character is relaxed to allow either a letter or a
digit". -/
def validHostLabel (l : Bytes) : Bool :=
  1 ≤ l.length && l.length ≤ 63 &&
  (match l.head? with | some c => isAlpha c || isDigit c | none => false) &&
  (match l.getLast? with | some c => isAlpha c || isDigit c | none => false) &&
  l.all (fun b => isAlpha b || isDigit b || b = 45)

/-- RFC 4252 §9 "client host name expressed as the FQDN in US-ASCII": a fully
qualified host name, labels per RFC 1123 §2.1 separated by dots, optionally
written in absolute form with one final dot (RFC 1034 §3.1: a name "which
ends with a dot" is absolute), and at most 255 octets in DNS wire form
(RFC 1034 §3.1: one length octet per label plus the root octet). -/
def validHostFqdn (d : Bytes) : Bool :=
  let body := if d.getLast? = some 46 then d.dropLast else d
  let labels := splitOnByte 46 body
  !body.isEmpty && labels.all validHostLabel &&
  (labels.map (fun l => l.length + 1)).sum + 1 ≤ 255

example : validHostFqdn (nm "client.example.com") = true ∧
    validHostFqdn (nm "client.example.com.") = true ∧
    validHostFqdn (nm "3com.example") = true ∧
    validHostFqdn [] = false ∧ validHostFqdn (nm "foo bar") = false ∧
    validHostFqdn (nm "a..b") = false := by decide

/-- RFC 4251 §6: algorithm and method names. Non-empty, at most 64
characters, printable US-ASCII with no comma, whitespace, control characters or
DEL; names are case-sensitive (byte equality). A name either has no "@" or
exactly one "@" followed by a fully qualified domain name. The same rules
apply to service names (RFC 4253 §10), authentication method names
(RFC 4252 §4), and request, channel and subsystem names (RFC 4254 §4, §5.1,
§5.4, §6.5: "the DNS extensibility naming convention outlined in [SSH-ARCH]"). -/
def validAlgName (n : Bytes) : Bool :=
  1 ≤ n.length && n.length ≤ 64 && n.all isVisible && !n.contains 44 &&
  match splitOnByte 64 n with
  | [_] => true
  | [_, dom] => validFqdn dom
  | _ => false

/-- RFC 4251 §6 examples and counter-examples, checked. -/
example : validAlgName (nm "3des-cbc") = true := by decide
example : validAlgName (nm "ourcipher-cbc@example.com") = true := by decide
example : validAlgName (nm "a@b@example.com") = false := by decide
example : validAlgName (nm "aes,cbc") = false := by decide
example : validAlgName (nm "aes cbc") = false := by decide
example : validLangTag (nm "en-US") = true ∧ validLangTag [] = true ∧
    validLangTag (nm "toolongtag") = false := by decide

/-! ## RFC 4251 §5 data types: decoding -/

/-- Why a payload is not a valid message. -/
inductive DecodeError where
  /-- A field runs past the end of the payload. -/
  | truncated
  /-- Bytes are left after the last field of a fixed-format message. -/
  | trailing
  /-- RFC 4251 §5 mpint: an unnecessary leading 0x00 or 0xFF byte, or the
  value zero not stored as the empty string. -/
  | mpintNotMinimal
  /-- RFC 4251 §5 name-list: an empty name, a non-US-ASCII byte, or a
  terminating null character. -/
  | badNameList
  /-- The payload has no message number byte. -/
  | emptyPayload
  deriving DecidableEq, Repr

/-- Decoders read a payload left to right. -/
abbrev Parser := StateT Bytes (Except DecodeError)

def pByte : Parser UInt8 := fun s =>
  match s with
  | [] => .error .truncated
  | b :: r => .ok (b, r)

def pTake (n : Nat) : Parser Bytes := fun s =>
  if s.length < n then .error .truncated else .ok (s.take n, s.drop n)

/-- The rest of the payload ("...." type-specific data). -/
def pRest : Parser Bytes := fun s => .ok (s, [])

/-- The payload must be fully consumed. -/
def pEnd : Parser Unit := fun s =>
  if s.isEmpty then .ok ((), []) else .error .trailing

/-- RFC 4251 §5 uint32: four bytes, most significant first. -/
def pU32 : Parser UInt32 := do
  let b ← pTake 4
  pure (UInt32.ofNat (beVal b))

/-- RFC 4251 §5 uint64: eight bytes, most significant first. -/
def pU64 : Parser UInt64 := do
  let b ← pTake 8
  pure (UInt64.ofNat (beVal b))

/-- RFC 4251 §5 boolean: one byte; 0 is FALSE and "All non-zero values MUST be
interpreted as TRUE". A receiver never rejects a boolean. -/
def pBool : Parser Bool := do
  let b ← pByte
  pure (b != 0)

/-- RFC 4251 §5 string: uint32 length, then exactly that many bytes. -/
def pStr : Parser Bytes := do
  let n ← pU32
  pTake n.toNat

/-- RFC 4251 §5 mpint, minimality: "Unnecessary leading bytes with the value 0
or 255 MUST NOT be included. The value zero MUST be stored as a string with
zero bytes of data." A leading 0x00 is necessary only when the next byte has
its top bit set; a leading 0xFF only when the next byte has its top bit
clear. -/
def mpintMinimal : Bytes → Bool
  | [] => true
  | [0] => false
  | 0 :: b :: _ => 128 ≤ b
  | 255 :: b :: _ => b < 128
  | _ => true

/-- RFC 4251 §5 mpint, value: two's complement, most significant byte first;
"Negative numbers have the value 1 as the most significant bit of the first
byte". -/
def twosVal (d : Bytes) : Int :=
  match d with
  | [] => 0
  | b :: _ =>
    if 128 ≤ b then (beVal d : Int) - (2 ^ (8 * d.length) : Nat)
    else (beVal d : Int)

/-- RFC 4251 §5 mpint: a string holding the minimal two's complement form.
Non-minimal forms are not mpints and are rejected. -/
def pMpint : Parser Int := do
  let d ← pStr
  if mpintMinimal d then pure (twosVal d) else throw .mpintNotMinimal

/-- RFC 4251 §5 name: "A name MUST have a non-zero length, and it MUST NOT
contain a comma", "MUST be in US-ASCII", and "Terminating null characters MUST
NOT be used ... for the individual names". The comma rule holds by
construction since names are split at commas. -/
def validListName (n : Bytes) : Bool :=
  !n.isEmpty && n.all isAscii && n.getLast? != some 0

/-- RFC 4251 §5 name-list contents: the empty string is the empty list;
otherwise the comma-separated names, each a valid name. -/
def splitNameList (d : Bytes) : Option (List Bytes) :=
  if d.isEmpty then some []
  else
    let parts := splitOnByte 44 d
    if parts.all validListName then some parts else none

/-- RFC 4251 §5 name-list. -/
def pNameList : Parser (List Bytes) := do
  let d ← pStr
  match splitNameList d with
  | some l => pure l
  | none => throw .badNameList

/-! ## RFC 4251 §5 data types: encoding -/

def encU32 (x : UInt32) : Bytes := beNat 4 x.toNat
def encU64 (x : UInt64) : Bytes := beNat 8 x.toNat

/-- "applications MUST NOT store values other than 0 and 1". -/
def encBool (b : Bool) : Bytes := [if b then 1 else 0]

/-- A string is its uint32 length and its bytes. The length must fit in a
uint32 (`FitsU32`); the packet-length limit (`SendPacket`) implies it. -/
def encStr (s : Bytes) : Bytes := beNat 4 s.length ++ s

def FitsU32 (s : Bytes) : Prop := s.length < 2 ^ 32

/-- Bit length of a natural number (0 for 0). Structural on a fuel bound. -/
def bitLenAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, x => if x = 0 then 0 else 1 + bitLenAux fuel (x / 2)

def bitLen (x : Nat) : Nat := bitLenAux x x

/-- The minimal two's complement bytes of `v`: zero is empty; a positive value
needs room for a clear sign bit; a negative value `-m` needs the fewest `k`
bytes with `m ≤ 2^(8k-1)`. -/
def mpintBytes (v : Int) : Bytes :=
  if v = 0 then []
  else if 0 < v then
    let n := v.toNat
    beNat ((bitLen n + 8) / 8) n
  else
    let m := (-v).toNat
    let k := (bitLen (m - 1) + 8) / 8
    beNat k (2 ^ (8 * k) - m)

/-- The mpint encoding relation of RFC 4251 §5: `d` represents `v` iff it is
minimal and its two's complement value is `v`. `mpintBytes` computes it. -/
def MpintRep (v : Int) (d : Bytes) : Prop := mpintMinimal d = true ∧ twosVal d = v

def encMpint (v : Int) : Bytes := encStr (mpintBytes v)

/-- A name-list is a string of the names joined by commas. -/
def encNameList (l : List Bytes) : Bytes := encStr (joinWith 44 l)

/-- RFC 4251 §5 examples, checked. -/
example : encU32 699921578 = [0x29, 0xb7, 0xf4, 0xaa] := by decide
example : mpintBytes 0 = [] := by decide
example : mpintBytes 0x9a378f9b2e332a7 = [0x09, 0xa3, 0x78, 0xf9, 0xb2, 0xe3, 0x32, 0xa7] := by
  decide
example : mpintBytes 0x80 = [0x00, 0x80] := by decide
example : mpintBytes (-0x1234) = [0xed, 0xcc] := by decide
example : mpintBytes (-0xdeadbeef) = [0xff, 0x21, 0x52, 0x41, 0x11] := by decide
example : twosVal [0xff, 0x21, 0x52, 0x41, 0x11] = -0xdeadbeef := by decide
example : mpintMinimal [0x00, 0x80] = true ∧ mpintMinimal [0x00, 0x7f] = false ∧
    mpintMinimal [0xff, 0x80] = false ∧ mpintMinimal [0xff] = true := by decide
example : splitNameList [] = some [] := by decide
example : splitNameList [0x7a, 0x6c, 0x69, 0x62, 0x2c, 0x6e, 0x6f, 0x6e, 0x65] =
    some [[0x7a, 0x6c, 0x69, 0x62], [0x6e, 0x6f, 0x6e, 0x65]] := by decide
example : splitNameList [0x7a, 0x2c] = none := by decide

/-! ## RFC 4251 §7, RFC 4253 §12, RFC 4252 §6, RFC 4254 §9: message numbers -/

def SSH_MSG_DISCONNECT : UInt8 := 1
def SSH_MSG_IGNORE : UInt8 := 2
def SSH_MSG_UNIMPLEMENTED : UInt8 := 3
def SSH_MSG_DEBUG : UInt8 := 4
def SSH_MSG_SERVICE_REQUEST : UInt8 := 5
def SSH_MSG_SERVICE_ACCEPT : UInt8 := 6
def SSH_MSG_KEXINIT : UInt8 := 20
def SSH_MSG_NEWKEYS : UInt8 := 21
def SSH_MSG_KEXDH_INIT : UInt8 := 30
def SSH_MSG_KEXDH_REPLY : UInt8 := 31
def SSH_MSG_USERAUTH_REQUEST : UInt8 := 50
def SSH_MSG_USERAUTH_FAILURE : UInt8 := 51
def SSH_MSG_USERAUTH_SUCCESS : UInt8 := 52
def SSH_MSG_USERAUTH_BANNER : UInt8 := 53
def SSH_MSG_USERAUTH_PK_OK : UInt8 := 60
def SSH_MSG_USERAUTH_PASSWD_CHANGEREQ : UInt8 := 60
def SSH_MSG_GLOBAL_REQUEST : UInt8 := 80
def SSH_MSG_REQUEST_SUCCESS : UInt8 := 81
def SSH_MSG_REQUEST_FAILURE : UInt8 := 82
def SSH_MSG_CHANNEL_OPEN : UInt8 := 90
def SSH_MSG_CHANNEL_OPEN_CONFIRMATION : UInt8 := 91
def SSH_MSG_CHANNEL_OPEN_FAILURE : UInt8 := 92
def SSH_MSG_CHANNEL_WINDOW_ADJUST : UInt8 := 93
def SSH_MSG_CHANNEL_DATA : UInt8 := 94
def SSH_MSG_CHANNEL_EXTENDED_DATA : UInt8 := 95
def SSH_MSG_CHANNEL_EOF : UInt8 := 96
def SSH_MSG_CHANNEL_CLOSE : UInt8 := 97
def SSH_MSG_CHANNEL_REQUEST : UInt8 := 98
def SSH_MSG_CHANNEL_SUCCESS : UInt8 := 99
def SSH_MSG_CHANNEL_FAILURE : UInt8 := 100

/-- RFC 4251 §7 ranges. -/
def isTransportGeneric (n : Nat) : Bool := 1 ≤ n && n ≤ 19
def isAlgNegotiation (n : Nat) : Bool := 20 ≤ n && n ≤ 29
def isKexMethodSpecific (n : Nat) : Bool := 30 ≤ n && n ≤ 49
def isUserauthGeneric (n : Nat) : Bool := 50 ≤ n && n ≤ 59
def isUserauthMethodSpecific (n : Nat) : Bool := 60 ≤ n && n ≤ 79
def isConnectionRange (n : Nat) : Bool := 80 ≤ n && n ≤ 127

/-- The numbers whose meaning the assigned RFCs fix independently of the
method in progress (RFC 4253 §12, RFC 4252 §6, RFC 4254 §9). -/
def fixedNumbers : List Nat :=
  [1, 2, 3, 4, 5, 6, 20, 21, 50, 51, 52, 53, 80, 81, 82] ++ (List.range 11).map (· + 90)

/-! ## RFC 4253 §11.1 and RFC 4254 §5.1, §5.2: code tables -/

/-- RFC 4253 §11.1 disconnect reason codes. -/
def SSH_DISCONNECT_HOST_NOT_ALLOWED_TO_CONNECT : UInt32 := 1
def SSH_DISCONNECT_PROTOCOL_ERROR : UInt32 := 2
def SSH_DISCONNECT_KEY_EXCHANGE_FAILED : UInt32 := 3
def SSH_DISCONNECT_RESERVED : UInt32 := 4
def SSH_DISCONNECT_MAC_ERROR : UInt32 := 5
def SSH_DISCONNECT_COMPRESSION_ERROR : UInt32 := 6
def SSH_DISCONNECT_SERVICE_NOT_AVAILABLE : UInt32 := 7
def SSH_DISCONNECT_PROTOCOL_VERSION_NOT_SUPPORTED : UInt32 := 8
def SSH_DISCONNECT_HOST_KEY_NOT_VERIFIABLE : UInt32 := 9
def SSH_DISCONNECT_CONNECTION_LOST : UInt32 := 10
def SSH_DISCONNECT_BY_APPLICATION : UInt32 := 11
def SSH_DISCONNECT_TOO_MANY_CONNECTIONS : UInt32 := 12
def SSH_DISCONNECT_AUTH_CANCELLED_BY_USER : UInt32 := 13
def SSH_DISCONNECT_NO_MORE_AUTH_METHODS_AVAILABLE : UInt32 := 14
def SSH_DISCONNECT_ILLEGAL_USER_NAME : UInt32 := 15

/-- RFC 4253 §11.1: a sender uses a code from the table (1-15) or the PRIVATE
USE range 0xFE000000-0xFFFFFFFF. Codes 0x10-0xFDFFFFFF are reserved for IETF
CONSENSUS assignment and none is assigned by the assigned RFCs. A receiver
accepts any uint32 ("All implementations MUST be able to process this
message"). -/
def disconnectReasonSendable (c : UInt32) : Bool :=
  (1 ≤ c && c ≤ 15) || 0xFE000000 ≤ c

/-- RFC 4254 §5.1 channel open failure reason codes. -/
def SSH_OPEN_ADMINISTRATIVELY_PROHIBITED : UInt32 := 1
def SSH_OPEN_CONNECT_FAILED : UInt32 := 2
def SSH_OPEN_UNKNOWN_CHANNEL_TYPE : UInt32 := 3
def SSH_OPEN_RESOURCE_SHORTAGE : UInt32 := 4

/-- RFC 4254 §5.1: table codes 1-4 or PRIVATE USE 0xFE000000-0xFFFFFFFF. -/
def openFailureReasonSendable (c : UInt32) : Bool :=
  (1 ≤ c && c ≤ 4) || 0xFE000000 ≤ c

/-- RFC 4254 §5.2 extended data type codes. -/
def SSH_EXTENDED_DATA_STDERR : UInt32 := 1

/-- RFC 4254 §5.2: code 1 or PRIVATE USE 0xFE000000-0xFFFFFFFF. -/
def extendedDataCodeSendable (c : UInt32) : Bool := c = 1 || 0xFE000000 ≤ c

/-! ## Message values -/

/-- RFC 4253 §7.1 SSH_MSG_KEXINIT fields. -/
structure KexInit where
  cookie : Bytes
  kexAlgs : List Bytes
  hostKeyAlgs : List Bytes
  encC2S : List Bytes
  encS2C : List Bytes
  macC2S : List Bytes
  macS2C : List Bytes
  compC2S : List Bytes
  compS2C : List Bytes
  langC2S : List Bytes
  langS2C : List Bytes
  firstKexFollows : Bool
  reserved : UInt32
  deriving DecidableEq, Repr

/-- RFC 4252 §5, §5.2, §7, §8, §9: the method-specific part of
SSH_MSG_USERAUTH_REQUEST. -/
inductive AuthMethod where
  /-- "none" (§5.2): no further fields. -/
  | methodNone
  /-- "publickey" with boolean FALSE (§7): algorithm name and key blob. -/
  | publickeyQuery (alg blob : Bytes)
  /-- "publickey" with boolean TRUE (§7): algorithm, key and signature. -/
  | publickeySigned (alg key sig : Bytes)
  /-- "password" with boolean FALSE (§8): the password. -/
  | password (pw : Bytes)
  /-- "password" with boolean TRUE (§8): old and new password. -/
  | passwordChange (old new : Bytes)
  /-- "hostbased" (§9). -/
  | hostbased (alg hostKey hostName clientUser sig : Bytes)
  /-- Any other method name, with its method-specific fields as raw bytes. -/
  | other (name fields : Bytes)
  deriving DecidableEq, Repr

/-- RFC 4254 §4, §7.1: global request kinds. -/
inductive GlobalReq where
  | tcpipForward (addr : Bytes) (port : UInt32)
  | cancelTcpipForward (addr : Bytes) (port : UInt32)
  | other (name data : Bytes)
  deriving DecidableEq, Repr

/-- RFC 4254 §5.1, §6.1, §6.3.2, §7.2: channel types and their open data. -/
inductive ChanType where
  | session
  | x11 (origAddr : Bytes) (origPort : UInt32)
  | forwardedTcpip (connAddr : Bytes) (connPort : UInt32) (origAddr : Bytes) (origPort : UInt32)
  | directTcpip (host : Bytes) (port : UInt32) (origAddr : Bytes) (origPort : UInt32)
  | other (name data : Bytes)
  deriving DecidableEq, Repr

/-- RFC 4254 §5.4, §6.2-§6.10: channel request kinds. -/
inductive ChanReq where
  | ptyReq (term : Bytes) (cols rows widthPx heightPx : UInt32) (modes : Bytes)
  | x11Req (single : Bool) (authProto authCookie : Bytes) (screen : UInt32)
  | env (name value : Bytes)
  | shell
  | exec (command : Bytes)
  | subsystem (name : Bytes)
  | windowChange (cols rows widthPx heightPx : UInt32)
  | xonXoff (clientCanDo : Bool)
  | signal (name : Bytes)
  | exitStatus (status : UInt32)
  | exitSignal (name : Bytes) (coreDumped : Bool) (msg lang : Bytes)
  | other (name data : Bytes)
  deriving DecidableEq, Repr

/-- Every message of the scope. `unrecognized` is a payload whose number has
no meaning in the current context (RFC 4253 §11.4). -/
inductive Msg where
  | disconnect (reason : UInt32) (desc lang : Bytes)
  | ignore (data : Bytes)
  | unimplemented (seq : UInt32)
  | debug (alwaysDisplay : Bool) (msg lang : Bytes)
  | serviceRequest (name : Bytes)
  | serviceAccept (name : Bytes)
  | kexinit (k : KexInit)
  | newkeys
  | kexdhInit (e : Int)
  | kexdhReply (hostKey : Bytes) (f : Int) (sig : Bytes)
  | userauthRequest (user service : Bytes) (method : AuthMethod)
  | userauthFailure (canContinue : List Bytes) (partialSuccess : Bool)
  | userauthSuccess
  | userauthBanner (msg lang : Bytes)
  | userauthPkOk (alg blob : Bytes)
  | userauthPasswdChangereq (prompt lang : Bytes)
  | globalRequest (wantReply : Bool) (req : GlobalReq)
  | requestSuccess (data : Bytes)
  | requestFailure
  | channelOpen (sender window maxPacket : UInt32) (t : ChanType)
  | channelOpenConfirmation (recipient sender window maxPacket : UInt32) (data : Bytes)
  | channelOpenFailure (recipient reason : UInt32) (desc lang : Bytes)
  | channelWindowAdjust (recipient bytesToAdd : UInt32)
  | channelData (recipient : UInt32) (data : Bytes)
  | channelExtendedData (recipient code : UInt32) (data : Bytes)
  | channelEof (recipient : UInt32)
  | channelClose (recipient : UInt32)
  | channelRequest (recipient : UInt32) (wantReply : Bool) (req : ChanReq)
  | channelSuccess (recipient : UInt32)
  | channelFailure (recipient : UInt32)
  | unrecognized (n : UInt8) (body : Bytes)
  deriving DecidableEq, Repr

/-! ## Decoding context

Numbers 30-49 are reused by key exchange methods (RFC 4253 §12) and 60-79 by
authentication methods (RFC 4252 §6), so their meaning depends on the
exchange in progress. -/

inductive KexMethodCtx where
  /-- diffie-hellman-group1-sha1 or diffie-hellman-group14-sha1 (§8). -/
  | dh
  /-- Any other key exchange method: its messages are outside this spec. -/
  | other
  deriving DecidableEq, Repr

inductive AuthCtx where
  /-- The last request sent was "publickey": 60 is SSH_MSG_USERAUTH_PK_OK. -/
  | publickey
  /-- The last request sent was "password": 60 is
  SSH_MSG_USERAUTH_PASSWD_CHANGEREQ. -/
  | password
  /-- Another method, or none: 60-79 have no meaning here. -/
  | other
  deriving DecidableEq, Repr

structure Ctx where
  kex : Option KexMethodCtx
  auth : AuthCtx
  deriving DecidableEq, Repr

/-! ## Message decoding -/

/-- RFC 4252 §5, §5.2, §7, §8, §9: the method-specific fields. The boolean of
"publickey" and "password" picks the format; any non-zero byte is TRUE. -/
def pAuthMethod (meth : Bytes) : Parser AuthMethod :=
  if meth = nm "none" then do
    pEnd; pure .methodNone
  else if meth = nm "publickey" then do
    let signed ← pBool
    let alg ← pStr
    let key ← pStr
    if signed then do
      let sig ← pStr
      pEnd; pure (.publickeySigned alg key sig)
    else do
      pEnd; pure (.publickeyQuery alg key)
  else if meth = nm "password" then do
    let change ← pBool
    let a ← pStr
    if change then do
      let b ← pStr
      pEnd; pure (.passwordChange a b)
    else do
      pEnd; pure (.password a)
  else if meth = nm "hostbased" then do
    let alg ← pStr
    let key ← pStr
    let host ← pStr
    let cuser ← pStr
    let sig ← pStr
    pEnd; pure (.hostbased alg key host cuser sig)
  else do
    let r ← pRest
    pure (.other meth r)

/-- RFC 4254 §4, §7.1. -/
def pGlobalReq (name : Bytes) : Parser GlobalReq :=
  if name = nm "tcpip-forward" then do
    let a ← pStr; let p ← pU32; pEnd; pure (.tcpipForward a p)
  else if name = nm "cancel-tcpip-forward" then do
    let a ← pStr; let p ← pU32; pEnd; pure (.cancelTcpipForward a p)
  else do
    let r ← pRest; pure (.other name r)

/-- RFC 4254 §6.1, §6.3.2, §7.2. -/
def pChanType (name : Bytes) : Parser ChanType :=
  if name = nm "session" then do
    pEnd; pure .session
  else if name = nm "x11" then do
    let a ← pStr; let p ← pU32; pEnd; pure (.x11 a p)
  else if name = nm "forwarded-tcpip" then do
    let a ← pStr; let p ← pU32; let oa ← pStr; let op ← pU32; pEnd
    pure (.forwardedTcpip a p oa op)
  else if name = nm "direct-tcpip" then do
    let a ← pStr; let p ← pU32; let oa ← pStr; let op ← pU32; pEnd
    pure (.directTcpip a p oa op)
  else do
    let r ← pRest; pure (.other name r)

/-- RFC 4254 §6.2-§6.10. -/
def pChanReq (name : Bytes) : Parser ChanReq :=
  if name = nm "pty-req" then do
    let t ← pStr; let c ← pU32; let r ← pU32; let w ← pU32; let h ← pU32
    let m ← pStr; pEnd; pure (.ptyReq t c r w h m)
  else if name = nm "x11-req" then do
    let s ← pBool; let p ← pStr; let ck ← pStr; let n ← pU32; pEnd
    pure (.x11Req s p ck n)
  else if name = nm "env" then do
    let a ← pStr; let b ← pStr; pEnd; pure (.env a b)
  else if name = nm "shell" then do
    pEnd; pure .shell
  else if name = nm "exec" then do
    let c ← pStr; pEnd; pure (.exec c)
  else if name = nm "subsystem" then do
    let s ← pStr; pEnd; pure (.subsystem s)
  else if name = nm "window-change" then do
    let c ← pU32; let r ← pU32; let w ← pU32; let h ← pU32; pEnd
    pure (.windowChange c r w h)
  else if name = nm "xon-xoff" then do
    let b ← pBool; pEnd; pure (.xonXoff b)
  else if name = nm "signal" then do
    let s ← pStr; pEnd; pure (.signal s)
  else if name = nm "exit-status" then do
    let s ← pU32; pEnd; pure (.exitStatus s)
  else if name = nm "exit-signal" then do
    let s ← pStr; let c ← pBool; let m ← pStr; let l ← pStr; pEnd
    pure (.exitSignal s c m l)
  else do
    let r ← pRest; pure (.other name r)

/-- The body after the message number. -/
def pBody (ctx : Ctx) (n : UInt8) : Parser Msg :=
  match n.toNat with
  -- RFC 4253 §11.1
  | 1 => do let r ← pU32; let d ← pStr; let l ← pStr; pEnd; pure (.disconnect r d l)
  -- RFC 4253 §11.2
  | 2 => do let d ← pStr; pEnd; pure (.ignore d)
  -- RFC 4253 §11.4
  | 3 => do let s ← pU32; pEnd; pure (.unimplemented s)
  -- RFC 4253 §11.3
  | 4 => do let a ← pBool; let m ← pStr; let l ← pStr; pEnd; pure (.debug a m l)
  -- RFC 4253 §10
  | 5 => do let s ← pStr; pEnd; pure (.serviceRequest s)
  | 6 => do let s ← pStr; pEnd; pure (.serviceAccept s)
  -- RFC 4253 §7.1
  | 20 => do
    let cookie ← pTake 16
    let kex ← pNameList; let hk ← pNameList
    let ec ← pNameList; let es ← pNameList
    let mc ← pNameList; let ms ← pNameList
    let cc ← pNameList; let cs ← pNameList
    let lc ← pNameList; let ls ← pNameList
    let f ← pBool; let r ← pU32; pEnd
    pure (.kexinit ⟨cookie, kex, hk, ec, es, mc, ms, cc, cs, lc, ls, f, r⟩)
  -- RFC 4253 §7.3
  | 21 => do pEnd; pure .newkeys
  -- RFC 4253 §8, only inside a DH exchange
  | 30 =>
    if ctx.kex = some .dh then do let e ← pMpint; pEnd; pure (.kexdhInit e)
    else do let r ← pRest; pure (.unrecognized n r)
  | 31 =>
    if ctx.kex = some .dh then do
      let k ← pStr; let f ← pMpint; let s ← pStr; pEnd; pure (.kexdhReply k f s)
    else do let r ← pRest; pure (.unrecognized n r)
  -- RFC 4252 §5
  | 50 => do
    let u ← pStr; let s ← pStr; let m ← pStr
    let meth ← pAuthMethod m
    pure (.userauthRequest u s meth)
  -- RFC 4252 §5.1
  | 51 => do let l ← pNameList; let p ← pBool; pEnd; pure (.userauthFailure l p)
  | 52 => do pEnd; pure .userauthSuccess
  -- RFC 4252 §5.4
  | 53 => do let m ← pStr; let l ← pStr; pEnd; pure (.userauthBanner m l)
  -- RFC 4252 §7 and §8: 60 depends on the method in progress
  | 60 =>
    match ctx.auth with
    | .publickey => do let a ← pStr; let b ← pStr; pEnd; pure (.userauthPkOk a b)
    | .password => do let p ← pStr; let l ← pStr; pEnd; pure (.userauthPasswdChangereq p l)
    | .other => do let r ← pRest; pure (.unrecognized n r)
  -- RFC 4254 §4
  | 80 => do
    let name ← pStr; let w ← pBool
    let req ← pGlobalReq name
    pure (.globalRequest w req)
  | 81 => do let r ← pRest; pure (.requestSuccess r)
  | 82 => do pEnd; pure .requestFailure
  -- RFC 4254 §5.1
  | 90 => do
    let t ← pStr; let s ← pU32; let w ← pU32; let m ← pU32
    let ct ← pChanType t
    pure (.channelOpen s w m ct)
  | 91 => do
    let r ← pU32; let s ← pU32; let w ← pU32; let m ← pU32; let d ← pRest
    pure (.channelOpenConfirmation r s w m d)
  | 92 => do
    let r ← pU32; let c ← pU32; let d ← pStr; let l ← pStr; pEnd
    pure (.channelOpenFailure r c d l)
  -- RFC 4254 §5.2
  | 93 => do let r ← pU32; let b ← pU32; pEnd; pure (.channelWindowAdjust r b)
  | 94 => do let r ← pU32; let d ← pStr; pEnd; pure (.channelData r d)
  | 95 => do let r ← pU32; let c ← pU32; let d ← pStr; pEnd; pure (.channelExtendedData r c d)
  -- RFC 4254 §5.3
  | 96 => do let r ← pU32; pEnd; pure (.channelEof r)
  | 97 => do let r ← pU32; pEnd; pure (.channelClose r)
  -- RFC 4254 §5.4
  | 98 => do
    let r ← pU32; let t ← pStr; let w ← pBool
    let req ← pChanReq t
    pure (.channelRequest r w req)
  | 99 => do let r ← pU32; pEnd; pure (.channelSuccess r)
  | 100 => do let r ← pU32; pEnd; pure (.channelFailure r)
  -- RFC 4253 §11.4: every other number is unrecognized
  | _ => do let r ← pRest; pure (.unrecognized n r)

/-- The meaning of a (decrypted, decompressed) payload. The first byte is the
message number (RFC 4251 §7). -/
def decodeMsg (ctx : Ctx) (payload : Bytes) : Except DecodeError Msg :=
  match payload with
  | [] => .error .emptyPayload
  | n :: body => (pBody ctx n).run' body

/-! ## Message encoding -/

def encAuthMethod : AuthMethod → Bytes
  | .methodNone => encStr (nm "none")
  | .publickeyQuery a b => encStr (nm "publickey") ++ encBool false ++ encStr a ++ encStr b
  | .publickeySigned a k s =>
    encStr (nm "publickey") ++ encBool true ++ encStr a ++ encStr k ++ encStr s
  | .password p => encStr (nm "password") ++ encBool false ++ encStr p
  | .passwordChange o n => encStr (nm "password") ++ encBool true ++ encStr o ++ encStr n
  | .hostbased a k h u s =>
    encStr (nm "hostbased") ++ encStr a ++ encStr k ++ encStr h ++ encStr u ++ encStr s
  | .other name f => encStr name ++ f

def encGlobalReq (w : Bool) : GlobalReq → Bytes
  | .tcpipForward a p => encStr (nm "tcpip-forward") ++ encBool w ++ encStr a ++ encU32 p
  | .cancelTcpipForward a p =>
    encStr (nm "cancel-tcpip-forward") ++ encBool w ++ encStr a ++ encU32 p
  | .other name d => encStr name ++ encBool w ++ d

def chanTypeName : ChanType → Bytes
  | .session => nm "session"
  | .x11 .. => nm "x11"
  | .forwardedTcpip .. => nm "forwarded-tcpip"
  | .directTcpip .. => nm "direct-tcpip"
  | .other name _ => name

def chanTypeData : ChanType → Bytes
  | .session => []
  | .x11 a p => encStr a ++ encU32 p
  | .forwardedTcpip a p oa op => encStr a ++ encU32 p ++ encStr oa ++ encU32 op
  | .directTcpip a p oa op => encStr a ++ encU32 p ++ encStr oa ++ encU32 op
  | .other _ d => d

def chanReqName : ChanReq → Bytes
  | .ptyReq .. => nm "pty-req"
  | .x11Req .. => nm "x11-req"
  | .env .. => nm "env"
  | .shell => nm "shell"
  | .exec .. => nm "exec"
  | .subsystem .. => nm "subsystem"
  | .windowChange .. => nm "window-change"
  | .xonXoff .. => nm "xon-xoff"
  | .signal .. => nm "signal"
  | .exitStatus .. => nm "exit-status"
  | .exitSignal .. => nm "exit-signal"
  | .other name _ => name

def chanReqData : ChanReq → Bytes
  | .ptyReq t c r w h m => encStr t ++ encU32 c ++ encU32 r ++ encU32 w ++ encU32 h ++ encStr m
  | .x11Req s p ck n => encBool s ++ encStr p ++ encStr ck ++ encU32 n
  | .env a b => encStr a ++ encStr b
  | .shell => []
  | .exec c => encStr c
  | .subsystem s => encStr s
  | .windowChange c r w h => encU32 c ++ encU32 r ++ encU32 w ++ encU32 h
  | .xonXoff b => encBool b
  | .signal s => encStr s
  | .exitStatus s => encU32 s
  | .exitSignal s c m l => encStr s ++ encBool c ++ encStr m ++ encStr l
  | .other _ d => d

def encKexInit (k : KexInit) : Bytes :=
  k.cookie ++ encNameList k.kexAlgs ++ encNameList k.hostKeyAlgs ++
  encNameList k.encC2S ++ encNameList k.encS2C ++
  encNameList k.macC2S ++ encNameList k.macS2C ++
  encNameList k.compC2S ++ encNameList k.compS2C ++
  encNameList k.langC2S ++ encNameList k.langS2C ++
  encBool k.firstKexFollows ++ encU32 k.reserved

/-- The payload of a message: its number, then its fields in order. -/
def encodeMsg : Msg → Bytes
  | .disconnect r d l => [1] ++ encU32 r ++ encStr d ++ encStr l
  | .ignore d => [2] ++ encStr d
  | .unimplemented s => [3] ++ encU32 s
  | .debug a m l => [4] ++ encBool a ++ encStr m ++ encStr l
  | .serviceRequest s => [5] ++ encStr s
  | .serviceAccept s => [6] ++ encStr s
  | .kexinit k => [20] ++ encKexInit k
  | .newkeys => [21]
  | .kexdhInit e => [30] ++ encMpint e
  | .kexdhReply k f s => [31] ++ encStr k ++ encMpint f ++ encStr s
  | .userauthRequest u s m => [50] ++ encStr u ++ encStr s ++ encAuthMethod m
  | .userauthFailure l p => [51] ++ encNameList l ++ encBool p
  | .userauthSuccess => [52]
  | .userauthBanner m l => [53] ++ encStr m ++ encStr l
  | .userauthPkOk a b => [60] ++ encStr a ++ encStr b
  | .userauthPasswdChangereq p l => [60] ++ encStr p ++ encStr l
  | .globalRequest w r => [80] ++ encGlobalReq w r
  | .requestSuccess d => [81] ++ d
  | .requestFailure => [82]
  | .channelOpen s w m t => [90] ++ encStr (chanTypeName t) ++ encU32 s ++ encU32 w ++ encU32 m ++ chanTypeData t
  | .channelOpenConfirmation r s w m d => [91] ++ encU32 r ++ encU32 s ++ encU32 w ++ encU32 m ++ d
  | .channelOpenFailure r c d l => [92] ++ encU32 r ++ encU32 c ++ encStr d ++ encStr l
  | .channelWindowAdjust r b => [93] ++ encU32 r ++ encU32 b
  | .channelData r d => [94] ++ encU32 r ++ encStr d
  | .channelExtendedData r c d => [95] ++ encU32 r ++ encU32 c ++ encStr d
  | .channelEof r => [96] ++ encU32 r
  | .channelClose r => [97] ++ encU32 r
  | .channelRequest r w q => [98] ++ encU32 r ++ encStr (chanReqName q) ++ encBool w ++ chanReqData q
  | .channelSuccess r => [99] ++ encU32 r
  | .channelFailure r => [100] ++ encU32 r
  | .unrecognized n b => [n] ++ b

/-- The message number of a message. -/
def msgNum (m : Msg) : Nat := ((encodeMsg m).headD 0).toNat

/-! ## Sender rules for message contents -/

inductive Side where
  | client
  | server
  deriving DecidableEq, Repr

/-- Which side may send a message. `none` means either side.
RFC 4253 §8 (KEXDH_INIT from C, KEXDH_REPLY from S), §10 (service request
from the client, accept from the server), RFC 4252 §5-§6 (the client sends
only SSH_MSG_USERAUTH_REQUEST; FAILURE, SUCCESS, BANNER and 60-79 are sent
only by the server). -/
def senderOf : Msg → Option Side
  | .serviceRequest _ => some .client
  | .serviceAccept _ => some .server
  | .kexdhInit _ => some .client
  | .kexdhReply .. => some .server
  | .userauthRequest .. => some .client
  | .userauthFailure .. => some .server
  | .userauthSuccess => some .server
  | .userauthBanner .. => some .server
  | .userauthPkOk .. => some .server
  | .userauthPasswdChangereq .. => some .server
  | _ => none

/-- Names that have their own constructor; `other` must not use them, so each
byte string has one meaning. -/
def authMethodKnown : List Bytes := [nm "none", nm "publickey", nm "password", nm "hostbased"]
def globalReqKnown : List Bytes := [nm "tcpip-forward", nm "cancel-tcpip-forward"]
def chanTypeKnown : List Bytes := [nm "session", nm "x11", nm "forwarded-tcpip", nm "direct-tcpip"]
def chanReqKnown : List Bytes :=
  [nm "pty-req", nm "x11-req", nm "env", nm "shell", nm "exec", nm "subsystem",
   nm "window-change", nm "xon-xoff", nm "signal", nm "exit-status", nm "exit-signal"]

/-- RFC 4254 §6.10 signal names: the 13 POSIX names, or "sig-name@xyz" where
neither part contains "@". -/
def stdSignals : List Bytes :=
  [nm "ABRT", nm "ALRM", nm "FPE", nm "HUP", nm "ILL", nm "INT", nm "KILL",
   nm "PIPE", nm "QUIT", nm "SEGV", nm "TERM", nm "USR1", nm "USR2"]

def validSignalName (s : Bytes) : Bool :=
  stdSignals.contains s || (splitOnByte 64 s).length = 2

/-! ### RFC 4254 §8 terminal modes -/

/-- How an encoded terminal-mode stream ends. -/
inductive ModesEnd where
  /-- TTY_OP_END (0), with any bytes that follow it. -/
  | ttyOpEnd (after : Bytes)
  /-- An opcode 160-255: "not yet defined, and cause parsing to stop"; the
  remaining bytes are not parsed. -/
  | undefinedOpcode (op : UInt8) (after : Bytes)
  deriving DecidableEq, Repr

/-- RFC 4254 §8: opcode-argument pairs; opcodes 1-159 take a uint32
argument; the stream is terminated by TTY_OP_END (0x00). A stream that runs
out before a terminator, or inside an argument, is truncated. -/
def decodeModes : Bytes → Except DecodeError (List (UInt8 × UInt32) × ModesEnd)
  | [] => .error .truncated
  | op :: r =>
    if op = 0 then .ok ([], .ttyOpEnd r)
    else if 160 ≤ op then .ok ([], .undefinedOpcode op r)
    else
      match r with
      | a :: b :: c :: d :: r' =>
        match decodeModes r' with
        | .ok (l, e) => .ok ((op, UInt32.ofNat (beVal [a, b, c, d])) :: l, e)
        | .error err => .error err
      | _ => .error .truncated

/-- RFC 4254 §8 opcode table. -/
def definedModeOpcodes : List Nat :=
  (List.range 18).map (· + 1) ++ (List.range 12).map (· + 30) ++
  (List.range 13).map (· + 50) ++ (List.range 6).map (· + 70) ++
  (List.range 4).map (· + 90) ++ [128, 129]

/-- Opcode-argument pairs, each opcode followed by its uint32 argument. -/
def encModePairs (l : List (UInt8 × UInt32)) : Bytes :=
  (l.map (fun (op, a) => op :: encU32 a)).flatten

/-- A sender's mode stream ending in TTY_OP_END: "The stream is terminated by
opcode TTY_OP_END (0x00)". -/
def encModes (l : List (UInt8 × UInt32)) : Bytes := encModePairs l ++ [0]

/-- RFC 4254 §8 sender rule: pairs with opcodes 1-159, then either
TTY_OP_END and nothing after it, or one opcode 160-255 followed by any bytes:
"Opcodes 160 to 255 are not yet defined, and cause parsing to stop (they
should only be used after any other data)". -/
def ModesSendValid (m : Bytes) : Prop :=
  ∃ l : List (UInt8 × UInt32), (∀ p ∈ l, 1 ≤ p.1 ∧ p.1 ≤ 159) ∧
    (m = encModes l ∨ ∃ op rest, 160 ≤ op ∧ m = encModePairs l ++ op :: rest)

/-- Every string field of a message fits a uint32 length. Implied by the
packet-length limit, stated for completeness. -/
def AuthMethod.SendValid : AuthMethod → Prop
  | .methodNone => True
  | .publickeyQuery a _ => validAlgName a
  | .publickeySigned a _ _ => validAlgName a
  -- RFC 4252 §8: passwords are ISO-10646 UTF-8
  | .password p => validUtf8 p
  | .passwordChange o n => validUtf8 o ∧ validUtf8 n
  -- RFC 4252 §9: host name "expressed as the FQDN in US-ASCII", user name UTF-8
  | .hostbased a _ h u _ => validAlgName a ∧ validHostFqdn h ∧ validUtf8 u
  -- RFC 4252 §4: method names follow RFC 4251 §6
  | .other name _ => validAlgName name ∧ name ∉ authMethodKnown

def GlobalReq.SendValid : GlobalReq → Prop
  | .tcpipForward _ _ => True
  | .cancelTcpipForward _ _ => True
  | .other name _ => validAlgName name ∧ name ∉ globalReqKnown

def ChanType.SendValid : ChanType → Prop
  | .other name _ => validAlgName name ∧ name ∉ chanTypeKnown
  | _ => True

/-- RFC 4254 §6: rules on channel request contents. -/
def ChanReq.SendValid (wantReply : Bool) : ChanReq → Prop
  | .ptyReq _ _ _ _ _ m => ModesSendValid m
  -- §6.3.1 "The 'x11 authentication cookie' MUST be hexadecimal encoded."
  | .x11Req _ _ ck _ => ck.all isHexDigit = true
  | .subsystem s => validAlgName s
  -- §6.7-§6.10: these formats carry the literal boolean FALSE
  | .windowChange .. => wantReply = false
  | .xonXoff _ => wantReply = false
  | .signal s => wantReply = false ∧ validSignalName s
  | .exitStatus _ => wantReply = false
  | .exitSignal s _ m l => wantReply = false ∧ validSignalName s ∧ validUtf8 m ∧ validLangTag l
  | .other name _ => validAlgName name ∧ name ∉ chanReqKnown
  | _ => True

/-- RFC 4253 §7.1 KEXINIT sender rules: a 16-byte cookie; each of the eight
algorithm name-lists contains at least one algorithm name and every name is a
valid algorithm name (RFC 4251 §6); the language lists hold RFC 3066 tags; the
reserved field is 0. "The 'cookie' MUST be a random value" is a property of
the generator, not of one message. -/
def KexInit.SendValid (k : KexInit) : Prop :=
  k.cookie.length = 16 ∧
  (∀ l ∈ [k.kexAlgs, k.hostKeyAlgs, k.encC2S, k.encS2C, k.macC2S, k.macS2C,
          k.compC2S, k.compS2C], l ≠ [] ∧ ∀ n ∈ l, validAlgName n = true) ∧
  (∀ l ∈ [k.langC2S, k.langS2C], ∀ n ∈ l, validLangTag n = true ∧ n ≠ []) ∧
  k.reserved = 0

/-- Every MUST the RFCs place on the content of a message a sender emits. -/
def Msg.SendValid : Msg → Prop
  | .disconnect r d l => disconnectReasonSendable r ∧ validUtf8 d ∧ validLangTag l
  | .ignore _ => True
  | .unimplemented _ => True
  | .debug _ m l => validUtf8 m ∧ validLangTag l
  | .serviceRequest s => validAlgName s
  | .serviceAccept s => validAlgName s
  | .kexinit k => k.SendValid
  | .newkeys => True
  | .kexdhInit _ => True      -- the value range is in `DhSendValid`
  | .kexdhReply _ _ _ => True  -- the value range is in `DhSendValid`
  -- RFC 4252 §5: user name UTF-8, service and method names US-ASCII
  | .userauthRequest u s m => validUtf8 u ∧ validAlgName s ∧ m.SendValid
  -- RFC 4252 §4, §5.2: "none" MUST NOT be listed as supported
  | .userauthFailure l _ => (∀ n ∈ l, validAlgName n = true) ∧ nm "none" ∉ l
  | .userauthSuccess => True
  | .userauthBanner m l => validUtf8 m ∧ validLangTag l
  | .userauthPkOk _ _ => True
  | .userauthPasswdChangereq p l => validUtf8 p ∧ validLangTag l
  | .globalRequest _ r => r.SendValid
  | .requestSuccess _ => True
  | .requestFailure => True
  | .channelOpen _ _ _ t => t.SendValid
  | .channelOpenConfirmation .. => True
  | .channelOpenFailure _ c d l => openFailureReasonSendable c ∧ validUtf8 d ∧ validLangTag l
  | .channelWindowAdjust .. => True
  | .channelData .. => True
  | .channelExtendedData _ c _ => extendedDataCodeSendable c
  | .channelEof _ => True
  | .channelClose _ => True
  | .channelRequest _ w q => q.SendValid w
  | .channelSuccess _ => True
  | .channelFailure _ => True
  -- An extension message (RFC 4251 §7: numbers 1-255; 30-49 and 60-79 "can be
  -- reused" by methods; 192-255 local extensions). Its content is the
  -- extension's. It must not carry a number whose meaning this spec fixes in
  -- every context; `MaySendIn` adds the context-dependent numbers.
  | .unrecognized n _ => n ≠ 0 ∧ n.toNat ∉ fixedNumbers

/-- A side may send `m`: its role allows it and its content follows the rules. -/
def MaySend (side : Side) (m : Msg) : Prop :=
  (senderOf m = none ∨ senderOf m = some side) ∧ m.SendValid

/-- In context `ctx`, what the receiver decodes is what was sent: each message
has one meaning (RFC 4251 §7, RFC 4253 §12, RFC 4252 §6: 30-49 and 60-79 mean
what the method in progress defines). -/
def MaySendIn (ctx : Ctx) (side : Side) (m : Msg) : Prop :=
  MaySend side m ∧ decodeMsg ctx (encodeMsg m) = .ok m

/-! ## Receiving a payload

A receiver must accept every payload that decodes, except where the RFC
itself requires a rejection (stated in the protocol rules below). Content
rules in `Msg.SendValid` bind the sender; the RFCs do not say whether a
receiver rejects a message that breaks one, so a receiver may accept it or
treat it as a protocol error. -/

inductive RecvResult where
  | accept (m : Msg)
  | reject (e : DecodeError)
  | rejectContent (m : Msg)
  deriving DecidableEq, Repr

def RecvAllowed (ctx : Ctx) (payload : Bytes) : RecvResult → Prop
  | .accept m => decodeMsg ctx payload = .ok m
  | .reject e => decodeMsg ctx payload = .error e
  | .rejectContent m => decodeMsg ctx payload = .ok m ∧ ¬ m.SendValid

/-! ## A party's local trace

Rules that relate what a party receives to what it does are stated over its
local trace: the messages it sent and received, in its own order. A `recv`
event is the point where the party processes the message (messages are
processed in the order received); it records the packet's sequence number
(RFC 4253 §6.4) and how the party handled it. -/

/-- Why a party treated a received message as an error. -/
inductive Refusal where
  /-- RFC 4253 §7.1: the peer sent, inside its key exchange window, a message
  that the window does not allow. -/
  | kexWindow
  /-- RFC 4252 §6: number 80 or higher before authentication is complete. -/
  | beforeAuth
  /-- The content breaks a sender rule (`RecvAllowed.rejectContent`). -/
  | content
  /-- RFC 4253 §8: a DH value outside [1, p-1]. -/
  | dhValue
  /-- An error defined by a layer above or by an extension. -/
  | other
  deriving DecidableEq, Repr

inductive Handling where
  /-- Acted on, or passed to the layer above. -/
  | processed
  /-- Dropped without effect. -/
  | ignored
  /-- Treated as an error. -/
  | refused (r : Refusal)
  deriving DecidableEq, Repr

inductive Ev where
  | send (m : Msg)
  | recv (seq : Nat) (m : Msg) (h : Handling)
  deriving DecidableEq, Repr

abbrev Trace := List Ev

/-- A party, described by the local traces it can produce. -/
abbrev Party := Trace → Prop

def sentMsgs (t : Trace) : List Msg :=
  t.filterMap (fun e => match e with | .send m => some m | _ => none)

def recvMsgs (t : Trace) : List Msg :=
  t.filterMap (fun e => match e with | .recv _ m _ => some m | _ => none)

def recvSeqMsgs (t : Trace) : List (Nat × Msg) :=
  t.filterMap (fun e => match e with | .recv s m _ => some (s, m) | _ => none)

def isRecvEv : Ev → Bool
  | .recv .. => true
  | _ => false

def isDisconnectMsg : Msg → Bool
  | .disconnect .. => true
  | _ => false

def isDisconnectSendAt (t : Trace) (j : Nat) : Bool :=
  match t[j]? with
  | some (Ev.send m) => isDisconnectMsg m
  | _ => false

/-- Neither side's DISCONNECT is in the trace. -/
def NoDisconnect (t : Trace) : Prop :=
  ∀ e ∈ t, match e with
    | .send m => isDisconnectMsg m = false
    | .recv _ m _ => isDisconnectMsg m = false

/-- The party has processed everything it received and can only wait for
input: the connection is open, it can still receive, and every event it can
produce next is a receive. A rule that a party "will respond" or "MUST
respond" holds at every such point. -/
def Idle (T : Party) (t : Trace) : Prop :=
  T t ∧ NoDisconnect t ∧ (∃ s m h, T (t ++ [.recv s m h])) ∧
  ∀ e, T (t ++ [e]) → isRecvEv e = true

/-- Number the elements of a list from 0. -/
def indexedFrom {α : Type} : Nat → List α → List (Nat × α)
  | _, [] => []
  | i, x :: xs => (i, x) :: indexedFrom (i + 1) xs

def indexed {α : Type} (l : List α) : List (Nat × α) := indexedFrom 0 l

/-! ## Primitives defined outside the SSH RFCs

These are parameters (see the header). Everything the SSH RFCs say about how
they are used is stated where they are used. -/

/-- The block algorithms of the CBC ciphers named in RFC 4253 §6.3. -/
inductive BlockAlg where
  | des | blowfish | twofish | aes | serpent | idea | cast128
  deriving DecidableEq, Repr

/-- Block length in bytes. RFC 4253 §6.3 states 8 for 3DES ("a block cipher
with 8-byte blocks") and Blowfish, and 16 for Twofish. The others come from
their own definitions: AES 16 (FIPS 197 §3.1, "128 bits"), Serpent 16
(128-bit blocks), IDEA 8 (64-bit blocks) and CAST-128 8 (RFC 2144 §2,
"64-bit plaintext"). -/
def BlockAlg.blockLen : BlockAlg → Nat
  | .des => 8
  | .blowfish => 8
  | .twofish => 16
  | .aes => 16
  | .serpent => 16
  | .idea => 8
  | .cast128 => 8

structure Prims where
  /-- The forward block function `E_key(block)` of a block algorithm. For
  `des` it is single DES (FIPS 46-3); 3des-cbc composes it (`des3Enc`). -/
  blockEnc : BlockAlg → (key block : Bytes) → Bytes
  /-- The inverse block function `D_key(block)`. -/
  blockDec : BlockAlg → (key block : Bytes) → Bytes
  /-- The first `n` bytes of the ARCFOUR key stream for `key`. -/
  arcfourStream : (key : Bytes) → (n : Nat) → Bytes
  /-- SHA-1 (FIPS 180-2), 20-byte output. -/
  sha1 : Bytes → Bytes
  /-- MD5 (RFC 1321), 16-byte output. -/
  md5 : Bytes → Bytes
  /-- `zlibOk prevIn prevOut input out`: `out` is a valid continuation of a
  zlib stream (RFC 1950/1951) whose earlier packets carried `prevOut` as the
  compression of `prevIn`, decompressing to exactly `input`, and ending with
  the partial flush of RFC 4253 §6.2 ("the current compressed block is ended
  and all data will be output. If the current block is not a stored block,
  one or more empty blocks are added after the current block to ensure that
  there are at least 8 bits, counting from the start of the end-of-block code
  of the current block to the end of the packet payload"). DEFLATE allows
  many encodings of the same data, so this is a relation. -/
  zlibOk : (prevIn prevOut : List Bytes) → (input out : Bytes) → Prop
  /-- DSS verification with SHA-1 (FIPS 186-2): key p q g y, signature r s,
  signed data. -/
  dssVerify : (p q g y : Int) → (r s : Nat) → (data : Bytes) → Bool
  /-- RSASSA-PKCS1-v1_5 verification with SHA-1 (RFC 3447): key e n,
  signature s, signed data. -/
  rsaVerify : (e n : Int) → (s : Nat) → (data : Bytes) → Bool
  /-- OpenPGP verification (RFC 2440) for "pgp-sign-rsa" / "pgp-sign-dss":
  algorithm name, key blob, signature blob, signed data. -/
  pgpVerify : (alg keyBlob sigBlob data : Bytes) → Bool

/-! ## RFC 4253 §6.6 host key and signature blobs -/

/-- "ssh-dss" public key: string "ssh-dss", mpint p, q, g, y. -/
def encDssKey (p q g y : Int) : Bytes :=
  encStr (nm "ssh-dss") ++ encMpint p ++ encMpint q ++ encMpint g ++ encMpint y

/-- "ssh-rsa" public key: string "ssh-rsa", mpint e, mpint n. -/
def encRsaKey (e n : Int) : Bytes := encStr (nm "ssh-rsa") ++ encMpint e ++ encMpint n

inductive HostKey where
  | dss (p q g y : Int)
  | rsa (e n : Int)
  deriving DecidableEq, Repr

def decodeHostKey (blob : Bytes) : Except DecodeError (Option HostKey) :=
  (do
    let id ← pStr
    if id = nm "ssh-dss" then do
      let p ← pMpint; let q ← pMpint; let g ← pMpint; let y ← pMpint; pEnd
      pure (some (HostKey.dss p q g y))
    else if id = nm "ssh-rsa" then do
      let e ← pMpint; let n ← pMpint; pEnd
      pure (some (HostKey.rsa e n))
    else pure none : Parser (Option HostKey)).run' blob

/-- A signature: string format identifier, string blob. "ssh-dss": the blob is
r then s, each a 160-bit unsigned integer "without lengths or padding", so
exactly 40 bytes. "ssh-rsa": the blob is s, unsigned, without lengths or
padding. -/
structure Signature where
  format : Bytes
  blob : Bytes
  deriving DecidableEq, Repr

def encSignature (s : Signature) : Bytes := encStr s.format ++ encStr s.blob

def decodeSignature (b : Bytes) : Except DecodeError Signature :=
  (do let f ← pStr; let s ← pStr; pEnd; pure (Signature.mk f s) : Parser Signature).run' b

/-- "Public key/certificate formats that do not explicitly specify a signature
format identifier MUST use the public key/certificate format identifier as
the signature identifier." -/
def signatureFormatMatches (keyFormat : Bytes) (s : Signature) : Prop := s.format = keyFormat

/-- §6.6: `sig` is a signature on `data` by the key `kS` of host key
algorithm `alg`, in the format that algorithm defines.
* "ssh-dss": K_S is the "ssh-dss" key encoding (string "ssh-dss", mpint p, q,
  g, y); the signature is string "ssh-dss", string dss_signature_blob with r
  then s as 160-bit unsigned integers (40 bytes); DSS with SHA-1.
* "ssh-rsa": K_S is string "ssh-rsa", mpint e, mpint n; the signature is
  string "ssh-rsa", string rsa_signature_blob holding s unsigned in network
  byte order; RSASSA-PKCS1-v1_5 with SHA-1.
* "pgp-sign-rsa" / "pgp-sign-dss": "Certificates and public keys are encoded
  as: string certificate or public key format identifier, byte[n]
  key/certificate data", signatures as "string signature format identifier,
  byte[n] signature blob"; the identifier is the key format identifier
  ("MUST use the public key/certificate format identifier as the signature
  identifier"); the contents are OpenPGP.
Other host key algorithms are outside the assigned RFCs. -/
def SignatureVerifies (P : Prims) (alg kS sig data : Bytes) : Prop :=
  if alg = nm "ssh-dss" then
    ∃ p q g y s, decodeHostKey kS = .ok (some (HostKey.dss p q g y)) ∧
      decodeSignature sig = .ok s ∧ signatureFormatMatches alg s ∧ s.blob.length = 40 ∧
      P.dssVerify p q g y (beVal (s.blob.take 20)) (beVal (s.blob.drop 20)) data = true
  else if alg = nm "ssh-rsa" then
    ∃ e n s, decodeHostKey kS = .ok (some (HostKey.rsa e n)) ∧
      decodeSignature sig = .ok s ∧ signatureFormatMatches alg s ∧
      P.rsaVerify e n (beVal s.blob) data = true
  else if alg = nm "pgp-sign-rsa" ∨ alg = nm "pgp-sign-dss" then
    ∃ keyData sigData, kS = encStr alg ++ keyData ∧ sig = encStr alg ++ sigData ∧
      P.pgpVerify alg kS sigData data = true
  else False

/-! ## RFC 4253 §4.2, §5.1 version exchange -/

/-- An identification line `SSH-protoversion-softwareversion SP comments`. -/
structure Ident where
  proto : Bytes
  software : Bytes
  comments : Option Bytes
  deriving DecidableEq, Repr

/-- The line without CR LF (the part that goes into the exchange hash). -/
def identBody (i : Ident) : Bytes :=
  nm "SSH-" ++ i.proto ++ [45] ++ i.software ++
  (match i.comments with
   | none => []
   | some c => 32 :: c)

def identLine (i : Ident) : Bytes := identBody i ++ [13, 10]

/-- "Both the 'protoversion' and 'softwareversion' strings MUST consist of
printable US-ASCII characters, with the exception of whitespace characters
and the minus sign (-)." -/
def versionChar (b : UInt8) : Bool := isVisible b && b != 45

/-- RFC 4253 §4.2 sender rules: protoversion "2.0"; version strings of version
characters; the null character MUST NOT be sent; at most 255 characters
including CR LF. The line ends at its CR LF ("terminated by a single Carriage
Return and a single Line Feed"), so the body holds neither CR nor LF. -/
def Ident.SendValid (i : Ident) : Prop :=
  i.proto = nm "2.0" ∧ i.software.all versionChar ∧
  (∀ c, i.comments = some c → ¬ c.contains 0 ∧ ¬ c.contains 13 ∧ ¬ c.contains 10) ∧
  (identLine i).length ≤ 255

/-- Why an identification exchange fails. -/
inductive IdentError where
  /-- No line terminator yet: more input is needed. -/
  | incomplete
  /-- The identification line is longer than 255 characters with CR LF. -/
  | tooLong
  /-- The line ends in LF without CR and the receiver requires CR LF. -/
  | missingCR
  /-- The client's first line does not begin with "SSH-" (only the server may
  send other lines first). -/
  | notIdent
  /-- No "-" after the protoversion. -/
  | malformed
  /-- protoversion or softwareversion holds a character outside
  `versionChar`. -/
  | badChar
  /-- The line holds a null character. -/
  | nullChar
  /-- The protoversion is not one this side accepts. -/
  | versionNotSupported (proto : Bytes)
  deriving DecidableEq, Repr

/-- RFC 4253 §4.2, §5: whether a receiver requires CR before LF. The RFC
allows both: the line MUST end in CR LF, and implementers "may want to
process the identification string without expecting the presence of the
carriage return character". -/
inductive IdentMode where
  | strict
  | lenient
  deriving DecidableEq, Repr

/-- The first line: its content up to the first LF, and the rest. -/
def splitLine : Bytes → Option (Bytes × Bytes)
  | [] => none
  | b :: r =>
    if b = 10 then some ([], r)
    else match splitLine r with
      | none => none
      | some (l, rest) => some (b :: l, rest)

/-- Strip the CR before LF. -/
def stripCR (mode : IdentMode) (l : Bytes) : Except IdentError Bytes :=
  match l.getLast? with
  | some 13 => .ok l.dropLast
  | _ => if mode = .lenient then .ok l else .error .missingCR

def startsWithSSH (l : Bytes) : Bool := l.take 4 == nm "SSH-"

/-- Parse an identification line body (no CR LF). `accepted` is the set of
protoversions this side accepts. -/
def parseIdentBody (accepted : List Bytes) (l : Bytes) : Except IdentError Ident :=
  if l.contains 0 then .error .nullChar
  else
    let r := l.drop 4
    match splitOnByte 45 r with
    | [] => .error .malformed
    | [_] => .error .malformed
    | proto :: _ =>
      let afterProto := r.drop (proto.length + 1)
      let software := afterProto.takeWhile (· != 32)
      let tail := afterProto.drop software.length
      let comments := match tail with
        | [] => none
        | _ :: c => some c
      if !(proto.all versionChar && software.all versionChar) then .error .badChar
      else if !(accepted.contains proto) then .error (.versionNotSupported proto)
      else .ok ⟨proto, software, comments⟩

/-- Protoversions a client accepts: "2.0", and "1.99" which "Clients using
protocol 2.0 MUST be able to identify ... as identical to '2.0'" (§5.1). -/
def clientAccepts : List Bytes := [nm "2.0", nm "1.99"]

/-- Protoversions a server accepts (compatibility mode is out of scope). -/
def serverAccepts : List Bytes := [nm "2.0"]

/-- One identification line from the front of the stream: body, raw line
length with terminator, and the rest of the stream. -/
def takeIdentLine (mode : IdentMode) (s : Bytes) : Except IdentError (Bytes × Bytes) :=
  match splitLine s with
  | none => .error .incomplete
  | some (l, rest) =>
    if l.length + 1 > 255 then .error .tooLong
    else match stripCR mode l with
      | .ok body => .ok (body, rest)
      | .error e => .error e

/-- What a server receives from a client: the identification line first
(only the server may send other lines), then binary packets. -/
def recvClientIdent (mode : IdentMode) (s : Bytes) : Except IdentError (Ident × Bytes) :=
  match takeIdentLine mode s with
  | .error e => .error e
  | .ok (body, rest) =>
    if !startsWithSSH body then .error .notIdent
    else match parseIdentBody serverAccepts body with
      | .ok i => .ok (i, rest)
      | .error e => .error e

/-- What a client receives from a server: zero or more lines that do not
begin with "SSH-" ("Clients MUST be able to process such lines"; they end at
LF since CR LF is only a SHOULD for them, and no length limit is set for
them), then the identification line, then binary packets. Returns the other
lines (without their CR LF or LF), the identification and the rest. -/
def recvServerIdentAux (mode : IdentMode) : Nat → Bytes → Except IdentError (List Bytes × Ident × Bytes)
  | 0, _ => .error .incomplete
  | fuel + 1, s =>
    match splitLine s with
    | none => .error .incomplete
    | some (l, rest) =>
      if startsWithSSH l then
        match takeIdentLine mode s with
        | .error e => .error e
        | .ok (body, rest') =>
          match parseIdentBody clientAccepts body with
          | .ok i => .ok ([], i, rest')
          | .error e => .error e
      else
        match recvServerIdentAux mode fuel rest with
        | .ok (ls, i, r) => .ok ((if l.getLast? = some 13 then l.dropLast else l) :: ls, i, r)
        | .error e => .error e

def recvServerIdent (mode : IdentMode) (s : Bytes) : Except IdentError (List Bytes × Ident × Bytes) :=
  recvServerIdentAux mode (s.length + 1) s

/-- What a server sends: lines that "MUST NOT begin with 'SSH-'", each
ending in CR LF or LF (CR LF is a SHOULD; the flag says which), then its
identification line. A client sends only its identification line. Binary
packets follow (§4.2: "All packets following the identification string SHALL
use the binary packet protocol"). -/
def ServerGreetingSendValid (pre : List (Bytes × Bool)) (i : Ident) (wire : Bytes) : Prop :=
  i.SendValid ∧ (∀ l ∈ pre, ¬ startsWithSSH l.1 ∧ ¬ l.1.contains 10 ∧ ¬ l.1.contains 13) ∧
  wire = (pre.map (fun (l, crlf) => l ++ (if crlf then [13, 10] else [10]))).flatten ++ identLine i

def ClientGreetingSendValid (i : Ident) (wire : Bytes) : Prop :=
  i.SendValid ∧ wire = identLine i

/-- RFC 4253 §4.2 example, checked. -/
example :
    (match recvClientIdent .strict
      [83, 83, 72, 45, 50, 46, 48, 45, 98, 105, 108, 108, 115, 83, 83, 72, 95, 51, 46, 54,
       46, 51, 113, 51, 13, 10] with
     | .ok (i, rest) =>
       decide (i = ⟨[50, 46, 48], [98, 105, 108, 108, 115, 83, 83, 72, 95, 51, 46, 54, 46,
         51, 113, 51], none⟩ ∧ rest = [])
     | .error _ => false) = true := by decide

/-- A bare LF ends the line only for a lenient receiver. -/
example : (match recvClientIdent .strict (nm "SSH-2.0-x\n") with
    | .error .missingCR => true | _ => false) = true := by decide
example : (match recvClientIdent .lenient (nm "SSH-2.0-x\n") with
    | .ok (i, _) => decide (i = ⟨nm "2.0", nm "x", none⟩) | _ => false) = true := by decide
example : (match recvClientIdent .strict (nm "SSH-1.5-x\r\n") with
    | .error (.versionNotSupported _) => true | _ => false) = true := by decide

/-! ## RFC 4253 §6 binary packet protocol -/

/-- The packet framing in one direction under the current algorithms.
`blockSize` is the cipher block size (§6: "a multiple of the cipher block size
or 8, whichever is larger"); `mac seq unencrypted` is the MAC bytes for the
negotiated MAC algorithm, of length `macLen`. Before the first NEWKEYS: no
encryption, MAC "none" with length zero (§6.4). -/
structure Framing where
  blockSize : Nat
  macLen : Nat
  mac : Nat → Bytes → Bytes

def Framing.align (f : Framing) : Nat := max f.blockSize 8

/-- The initial framing: cipher "none", MAC "none" (§6, §6.4). -/
def Framing.initial : Framing := ⟨8, 0, fun _ _ => []⟩

/-- The unencrypted packet: packet_length, padding_length, payload, padding.
"packet_length: The length of the packet in bytes, not including 'mac' or the
'packet_length' field itself." -/
def unencryptedPacket (payload padding : Bytes) : Bytes :=
  beNat 4 (1 + payload.length + padding.length) ++ [UInt8.ofNat padding.length] ++ payload ++ padding

/-- §6.4: "The sequence_number is initialized to zero for the first packet,
and is incremented after every packet ... It is never reset ... It wraps
around to zero after every 2^32 packets." The i-th packet (from 0) of a
direction has sequence number i mod 2^32. -/
def seqNo (i : Nat) : Nat := i % 2 ^ 32

/-- §6.4: "mac = MAC(key, sequence_number || unencrypted_packet)", with the
sequence number as uint32. `Framing.mac` receives the number and the packet;
this is the MAC input, for MAC algorithms parametrised over the bytes. -/
def macInput (seq : Nat) (unenc : Bytes) : Bytes := beNat 4 seq ++ unenc

/-- A sender's packet. The RFC's choices are the padding length and the
padding bytes ("Arbitrary-length padding"; "SHOULD consist of random bytes").
Rules: at least four bytes of padding and at most 255; the concatenation of
packet_length, padding_length, payload and padding is a multiple of the
alignment ("MUST be enforced, even when using stream ciphers"); the packet is
at least 16 bytes or the block size; the payload holds a message number;
packet_length fits a uint32; the MAC is computed over the sequence number and
the unencrypted packet. `peerMax` is the size the peer is known to process:
35000, unless "the identification string indicates that the other party is
able to process" more (§6.1). -/
def SendPacket (f : Framing) (peerMax seq : Nat) (payload : Bytes) (unenc mac : Bytes) : Prop :=
  ∃ padding : Bytes,
    4 ≤ padding.length ∧ padding.length ≤ 255 ∧
    payload ≠ [] ∧
    (5 + payload.length + padding.length) % f.align = 0 ∧
    max 16 f.blockSize ≤ 5 + payload.length + padding.length ∧
    1 + payload.length + padding.length < 2 ^ 32 ∧
    unenc = unencryptedPacket payload padding ∧
    mac = f.mac seq unenc ∧ mac.length = f.macLen ∧
    unenc.length + mac.length ≤ peerMax

/-- The rules a received (decrypted) packet can break. -/
inductive PacketError where
  /-- More bytes are needed. -/
  | incomplete
  /-- 4 + packet_length + mac_length exceeds the receiver's limit. -/
  | tooLong
  /-- 4 + packet_length is not a multiple of the alignment. -/
  | misaligned
  /-- 4 + packet_length is below 16 or the block size. -/
  | tooShort
  /-- padding_length < 4 ("There MUST be at least four bytes of padding"). -/
  | paddingTooShort
  /-- padding_length + 1 > packet_length, so n1 would be negative. -/
  | paddingExceedsPacket
  /-- No payload byte, so no message number. -/
  | emptyPayload
  /-- The MAC does not match. -/
  | macMismatch
  deriving DecidableEq, Repr

/-- The fields of a candidate packet at the front of the (decrypted) stream. -/
def pktLen (s : Bytes) : Nat := beVal (s.take 4)
def pktPadLen (s : Bytes) : Nat := (s.getD 4 0).toNat

/-- Each rule, as a predicate on the stream `s` (decrypted packet bytes, then
the MAC, then later packets). -/
def PacketViolates (f : Framing) (limit seq : Nat) (s : Bytes) : PacketError → Prop
  | .incomplete => s.length < 4 ∨ (4 ≤ s.length ∧ s.length < 4 + pktLen s + f.macLen)
  | .tooLong => 4 ≤ s.length ∧ 4 + pktLen s + f.macLen > limit
  | .misaligned => 4 ≤ s.length ∧ (4 + pktLen s) % f.align ≠ 0
  | .tooShort => 4 ≤ s.length ∧ 4 + pktLen s < max 16 f.blockSize
  | .paddingTooShort => 5 ≤ s.length ∧ pktPadLen s < 4
  | .paddingExceedsPacket => 5 ≤ s.length ∧ pktPadLen s + 1 > pktLen s
  | .emptyPayload => 5 ≤ s.length ∧ pktPadLen s + 1 = pktLen s
  | .macMismatch =>
    4 + pktLen s + f.macLen ≤ s.length ∧
    (s.drop (4 + pktLen s)).take f.macLen ≠ f.mac seq (s.take (4 + pktLen s))

/-- A packet is accepted: no rule is broken; then its payload and the rest of
the stream are determined. -/
def PacketAccepts (f : Framing) (limit seq : Nat) (s : Bytes) (payload rest : Bytes) : Prop :=
  (∀ e, ¬ PacketViolates f limit seq s e) ∧
  payload = (s.drop 5).take (pktLen s - pktPadLen s - 1) ∧
  rest = s.drop (4 + pktLen s + f.macLen)

/-- A packet is rejected with `e`: `e` is one of the broken rules. When
several rules are broken the RFC does not fix which one is reported, and a
receiver may report a length rule before the whole packet has arrived. -/
def PacketRejects (f : Framing) (limit seq : Nat) (s : Bytes) (e : PacketError) : Prop :=
  PacketViolates f limit seq s e

/-- §6.3, §6.4 on the wire: the packet_length, padding_length, payload and
padding of all packets in one direction are encrypted as one stream ("The
encrypted data in all packets sent in one direction SHOULD be considered a
single data stream"); the MAC follows each packet unencrypted ("MUST be
transmitted without encryption as the last part of the packet"). Each key
epoch starts a fresh stream with its own key and IV (§7.3); `CipherAlg.cipher`
gives the cipher of each algorithm. -/
structure Cipher where
  encrypt : Bytes → Bytes
  decrypt : Bytes → Bytes

/-- The cipher "none". -/
def Cipher.none : Cipher := ⟨id, id⟩

/-- Interleave the encrypted stream, cut at the packet lengths, with the MACs. -/
def interleave : List Nat → List Bytes → Bytes → Bytes
  | n :: ns, m :: ms, c => c.take n ++ m ++ interleave ns ms (c.drop n)
  | _, _, _ => []

/-- The wire bytes of a direction's packets (unencrypted packets `pkts` with
their MACs `macs`) under one cipher. -/
def wireOf (c : Cipher) (pkts macs : List Bytes) : Bytes :=
  interleave (pkts.map List.length) macs (c.encrypt pkts.flatten)

/-- §7.3: "This message is sent with the old keys and algorithms. All messages
sent after this message MUST use the new keys and algorithms. When this
message is received, the new keys and algorithms MUST be used for receiving."
The i-th packet of a direction, whose uncompressed payloads are `payloads`,
belongs to key epoch `epochIdx payloads i`: the number of NEWKEYS payloads
(exactly `[21]`, §7.3) before it. Epoch 0 is the initial state; epoch n+1
uses the output of the (n+1)-th key exchange (`epochAt`). The same function
serves the sender and the receiver of the direction. -/
def epochIdx (payloads : List Bytes) (i : Nat) : Nat :=
  ((payloads.take i).filter (· == [21])).length


/-! ## RFC 4253 §7.1 algorithm negotiation -/

/-- Whether a key exchange method needs an encryption-capable or a
signature-capable host key, and what each host key algorithm can do. "It MUST
be possible to determine this from the public key algorithm name." -/
structure AlgCaps where
  kexNeedsEnc : Bytes → Bool
  kexNeedsSig : Bytes → Bool
  hostKeyEnc : Bytes → Bool
  hostKeySig : Bytes → Bool

/-- The capabilities of the names defined in RFC 4253 §6.5, §6.6: both DH
methods need a signature-capable host key; ssh-dss, ssh-rsa, pgp-sign-rsa
and pgp-sign-dss sign. -/
def rfcCaps : AlgCaps where
  kexNeedsEnc := fun _ => false
  kexNeedsSig := fun n => n = nm "diffie-hellman-group1-sha1" || n = nm "diffie-hellman-group14-sha1"
  hostKeyEnc := fun _ => false
  hostKeySig := fun n =>
    n = nm "ssh-dss" || n = nm "ssh-rsa" || n = nm "pgp-sign-rsa" || n = nm "pgp-sign-dss"

/-- "Iterate over client's kex algorithms, one at a time. Choose the first
algorithm that satisfies the following conditions: the server also supports
the algorithm, if the algorithm requires an encryption-capable host key,
there is an encryption-capable algorithm on the server's
server_host_key_algorithms that is also supported by the client, and [the
same for signature-capable]." -/
def kexCandidate (caps : AlgCaps) (c s : KexInit) (a : Bytes) : Bool :=
  s.kexAlgs.contains a &&
  (!caps.kexNeedsEnc a || s.hostKeyAlgs.any (fun h => caps.hostKeyEnc h && c.hostKeyAlgs.contains h)) &&
  (!caps.kexNeedsSig a || s.hostKeyAlgs.any (fun h => caps.hostKeySig h && c.hostKeyAlgs.contains h))

/-- "If both sides make the same guess, that algorithm MUST be used.
Otherwise" the iteration above. -/
def chooseKex (caps : AlgCaps) (c s : KexInit) : Option Bytes :=
  match c.kexAlgs.head?, s.kexAlgs.head? with
  | some a, some b => if a = b then some a else c.kexAlgs.find? (kexCandidate caps c s)
  | _, _ => c.kexAlgs.find? (kexCandidate caps c s)

/-- "The first algorithm on the client's name-list that satisfies the
requirements and is also supported by the server MUST be chosen." -/
def chooseHostKey (caps : AlgCaps) (kex : Bytes) (c s : KexInit) : Option Bytes :=
  c.hostKeyAlgs.find? (fun h =>
    s.hostKeyAlgs.contains h &&
    (!caps.kexNeedsEnc kex || caps.hostKeyEnc h) &&
    (!caps.kexNeedsSig kex || caps.hostKeySig h))

/-- Encryption, MAC and compression: "the first algorithm on the client's
name-list that is also on the server's name-list". -/
def chooseFirst (client server : List Bytes) : Option Bytes :=
  client.find? (server.contains ·)

/-- Which category had no common algorithm. -/
inductive NegotiationFailure where
  | kex | hostKey | encC2S | encS2C | macC2S | macS2C | compC2S | compS2C
  deriving DecidableEq, Repr

structure Negotiated where
  kex : Bytes
  hostKey : Bytes
  encC2S : Bytes
  encS2C : Bytes
  macC2S : Bytes
  macS2C : Bytes
  compC2S : Bytes
  compS2C : Bytes
  deriving DecidableEq, Repr

/-- The negotiated algorithms, from the client's KEXINIT `c` and the server's
`s`. Languages: "Both parties MAY ignore this name-list." On failure "both
sides MUST disconnect". -/
def negotiate (caps : AlgCaps) (c s : KexInit) : Except NegotiationFailure Negotiated := do
  let kex ← (chooseKex caps c s).elim (.error .kex) .ok
  let hk ← (chooseHostKey caps kex c s).elim (.error .hostKey) .ok
  let ec ← (chooseFirst c.encC2S s.encC2S).elim (.error .encC2S) .ok
  let es ← (chooseFirst c.encS2C s.encS2C).elim (.error .encS2C) .ok
  let mc ← (chooseFirst c.macC2S s.macC2S).elim (.error .macC2S) .ok
  let ms ← (chooseFirst c.macS2C s.macS2C).elim (.error .macS2C) .ok
  let cc ← (chooseFirst c.compC2S s.compC2S).elim (.error .compC2S) .ok
  let cs ← (chooseFirst c.compS2C s.compS2C).elim (.error .compS2C) .ok
  pure ⟨kex, hk, ec, es, mc, ms, cc, cs⟩

/-- "The guess is considered wrong if: the kex algorithm and/or the host key
algorithm is guessed wrong (server and client have different preferred
algorithm), or if any of the other algorithms cannot be agreed upon." -/
def guessWrong (caps : AlgCaps) (c s : KexInit) : Bool :=
  c.kexAlgs.head? != s.kexAlgs.head? || c.hostKeyAlgs.head? != s.hostKeyAlgs.head? ||
  (match negotiate caps c s with | .ok _ => false | .error _ => true)

/-- "If the other party's guess was wrong, and this field was TRUE, the next
packet MUST be silently ignored ... If the guess was right, key exchange MUST
continue using the guessed packet." `peer` is the KEXINIT received; the
result says whether the next packet from the peer is ignored. -/
def ignoreNextPacket (caps : AlgCaps) (c s peer : KexInit) : Bool :=
  peer.firstKexFollows && guessWrong caps c s

/-- "If a guessed packet will be sent, this MUST be TRUE. If no guessed
packet will be sent, this MUST be FALSE." -/
def FirstKexFollowsHonest (k : KexInit) (guessedPacketSent : Bool) : Prop :=
  k.firstKexFollows = guessedPacketSent

/-! ## RFC 4253 §7.1, §9, §11: rules over a direction's messages -/

/-- "Once a party has sent a SSH_MSG_KEXINIT message for key exchange or
re-exchange, until it has sent a SSH_MSG_NEWKEYS message, it MUST NOT send any
messages other than: Transport layer generic messages (1 to 19) (but
SSH_MSG_SERVICE_REQUEST and SSH_MSG_SERVICE_ACCEPT MUST NOT be sent);
Algorithm negotiation messages (20 to 29) (but further SSH_MSG_KEXINIT
messages MUST NOT be sent); Specific key exchange method messages (30 to
49)." -/
def kexAllowed (n : Nat) : Bool :=
  (isTransportGeneric n && n != 5 && n != 6) || (isAlgNegotiation n && n != 20) ||
  isKexMethodSpecific n

/-- The messages a party sends, in order, respect the kex window. -/
def kexWindowOk : Bool → List Msg → Bool
  | _, [] => true
  | false, m :: r => if msgNum m = 20 then kexWindowOk true r else kexWindowOk false r
  | true, m :: r => if msgNum m = 21 then kexWindowOk false r else kexAllowed (msgNum m) && kexWindowOk true r

def KexWindowOk (sent : List Msg) : Prop := kexWindowOk false sent = true

/-- §4.2 "Key exchange will begin immediately after sending this identifier"
and §10 "After the key exchange, the client requests a service": before a
party's first NEWKEYS it sends only KEXINIT and the messages allowed during a
key exchange. -/
def beforeFirstKexOk : List Msg → Bool
  | [] => true
  | m :: r => if msgNum m = 21 then true else (msgNum m = 20 || kexAllowed (msgNum m)) && beforeFirstKexOk r

def BeforeFirstKexOk (sent : List Msg) : Prop := beforeFirstKexOk sent = true

/-- §11.1: "The sender MUST NOT send or receive any data after this message,
and the recipient MUST NOT accept any data after receiving this message." A
sent DISCONNECT is the last event of the sender's trace; after a received
DISCONNECT the recipient processes no further message. -/
def DisconnectRule (t : Trace) : Prop :=
  (∀ i, isDisconnectSendAt t i = true → i + 1 = t.length) ∧
  (∀ i s m h, t[i]? = some (Ev.recv s m h) → isDisconnectMsg m = true →
    ∀ j, i < j → j < t.length → ∀ s' m' h', t[j]? ≠ some (Ev.recv s' m' h'))

/-- §11.2: "All implementations MUST understand (and ignore) this message at
any time". -/
def IgnoreRule (t : Trace) : Prop :=
  ∀ (i : Nat) s d h, t[i]? = some (Ev.recv s (.ignore d) h) → h = Handling.ignored

/-- §11.4: "An implementation MUST respond to all unrecognized messages with an
SSH_MSG_UNIMPLEMENTED message in the order in which the messages were
received." `received` pairs each received message with its sequence number;
the UNIMPLEMENTED replies sent so far are, in order, a prefix of the sequence
numbers of the unrecognized ones. -/
def unrecognizedSeqs (received : List (Nat × Msg)) : List UInt32 :=
  received.filterMap (fun (seq, m) =>
    match m with
    | .unrecognized _ _ => some (UInt32.ofNat seq)
    | _ => none)

def unimplementedSent (sent : List Msg) : List UInt32 :=
  sent.filterMap (fun m => match m with | .unimplemented s => some s | _ => none)

def UnimplementedRepliesOk (received : List (Nat × Msg)) (sent : List Msg) : Prop :=
  unimplementedSent sent <+: unrecognizedSeqs received

/-- §11.4 over a party's trace: "An implementation MUST respond to all
unrecognized messages with an SSH_MSG_UNIMPLEMENTED message in the order in
which the messages were received. Such messages MUST be otherwise ignored."
* at every point, the UNIMPLEMENTED replies sent are, in order, a prefix of
  the sequence numbers of the unrecognized messages received so far;
* an unrecognized message is ignored, and its reply is sent before the party
  processes any later received message and before it sends a DISCONNECT
  (replies follow the order in which messages were received).
An unrecognized number 80 or higher that a server receives before
authentication is complete is answered by disconnecting instead (RFC 4252
§6, `ServerAuthGateOk`), so it is refused with `beforeAuth`. -/
def UnimplementedTraceOk (t : Trace) : Prop :=
  (∀ n, n ≤ t.length → UnimplementedRepliesOk (recvSeqMsgs (t.take n)) (sentMsgs (t.take n))) ∧
  ∀ i s n b h, t[i]? = some (Ev.recv s (.unrecognized n b) h) → h ≠ Handling.refused .beforeAuth →
    h = Handling.ignored ∧
    ∀ j, i < j → j < t.length →
      (∃ e, t[j]? = some e ∧ isRecvEv e = true) ∨ isDisconnectSendAt t j = true →
      ∃ k, i < k ∧ k < j ∧ t[k]? = some (Ev.send (.unimplemented (UInt32.ofNat s)))

/-- And every unrecognized message has its reply by the time the party can
only wait for input. -/
def UnimplementedComplete (T : Party) : Prop :=
  ∀ t, Idle T t → ∀ (i : Nat) s n b h, t[i]? = some (Ev.recv s (.unrecognized n b) h) →
    h ≠ Handling.refused .beforeAuth →
    ∃ k, i < k ∧ t[k]? = some (Ev.send (.unimplemented (UInt32.ofNat s)))

/-- In receive order, the peer is inside its key exchange window: the last
KEXINIT received came after the last NEWKEYS received. -/
def recvKexState : Bool → List Ev → Bool
  | st, [] => st
  | st, .recv _ m _ :: r =>
    recvKexState (if msgNum m = 20 then true else if msgNum m = 21 then false else st) r
  | st, _ :: r => recvKexState st r

def peerInKexWindow (t : Trace) (i : Nat) : Bool := recvKexState false (t.take i)

/-- §7.1: "during a key re-exchange, after sending a SSH_MSG_KEXINIT message,
each party MUST be prepared to process an arbitrary number of messages that
may be in-flight before receiving a SSH_MSG_KEXINIT message from the other
party." A message is refused for the key exchange window only if the peer
was inside its own window when it sent it (it had sent KEXINIT and not yet
NEWKEYS, in receive order) and the window does not allow its number. So any
number of messages received after this party's KEXINIT and before the peer's
are never refused for the key exchange. -/
def KexRefusalOk (t : Trace) : Prop :=
  ∀ i s m, t[i]? = some (Ev.recv s m (Handling.refused .kexWindow)) →
    peerInKexWindow t i = true ∧ kexAllowed (msgNum m) = false

/-- §9: "When this message is received, a party MUST respond with its own
SSH_MSG_KEXINIT message, except when the received SSH_MSG_KEXINIT already was
a reply." A KEXINIT received while this party is not in a key exchange is
answered by a KEXINIT; one received after this party's own KEXINIT is the
reply and needs none. Roles never change. -/
def MustAnswerKexinit (weSentKexinitSinceNewkeys : Bool) : Bool := !weSentKexinitSinceNewkeys

/-- §7.2: the session identifier is the exchange hash of the first key
exchange and "is not changed, even if keys are later re-exchanged". -/
def sessionId (hashes : List Bytes) : Option Bytes := hashes.head?

/-! ## RFC 4253 §8 Diffie-Hellman -/

/-- Oakley Group 2 (RFC 2409 §6.2), used by "diffie-hellman-group1-sha1". -/
def oakleyGroup2Prime : Nat :=
  0xFFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7EDEE386BFB5A899FA5AE9F24117C4B1FE649286651ECE65381FFFFFFFFFFFFFFFF

/-- Oakley Group 14 (RFC 3526 §3), used by "diffie-hellman-group14-sha1". -/
def oakleyGroup14Prime : Nat :=
  0xFFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7EDEE386BFB5A899FA5AE9F24117C4B1FE649286651ECE45B3DC2007CB8A163BF0598DA48361C55D39A69163FA8FD24CF5F83655D23DCA3AD961C62F356208552BB9ED529077096966D670C354E4ABC9804F1746C08CA18217C32905E462E36CE3BE39E772C180E86039B2783A2EC07A28FB5C55DF06F4C52C9DE2BCBF6955817183995497CEA956AE515D2261898FA051015728E5A8AACAA68FFFFFFFFFFFFFFFF

/-- A DH group: prime p, generator g, subgroup order q. Both groups have
generator 2 and p a safe prime, so q = (p-1)/2. -/
structure DhGroup where
  p : Nat
  g : Nat
  q : Nat

def group1 : DhGroup := ⟨oakleyGroup2Prime, 2, (oakleyGroup2Prime - 1) / 2⟩
def group14 : DhGroup := ⟨oakleyGroup14Prime, 2, (oakleyGroup14Prime - 1) / 2⟩

def dhGroupOf (kex : Bytes) : Option DhGroup :=
  if kex = nm "diffie-hellman-group1-sha1" then some group1
  else if kex = nm "diffie-hellman-group14-sha1" then some group14
  else none

/-- "Values of 'e' or 'f' that are not in the range [1, p-1] MUST NOT be sent
or accepted by either side. If this condition is violated, the key exchange
fails." -/
def dhValueOk (G : DhGroup) (v : Int) : Bool := 1 ≤ v && v ≤ (G.p : Int) - 1

/-- Step 1: "C generates a random number x (1 < x < q) and computes
e = g^x mod p." Step 2: "S generates a random number y (0 < y < q) and
computes f = g^y mod p ... K = e^y mod p". Step 3: "C then computes
K = f^x mod p". -/
def ClientDhOk (G : DhGroup) (x : Nat) (e : Int) : Prop :=
  1 < x ∧ x < G.q ∧ e = ((G.g ^ x % G.p : Nat) : Int) ∧ dhValueOk G e

def ServerDhOk (G : DhGroup) (y : Nat) (e f : Int) (K : Int) : Prop :=
  0 < y ∧ y < G.q ∧ dhValueOk G e ∧ f = ((G.g ^ y % G.p : Nat) : Int) ∧ dhValueOk G f ∧
  K = ((e.toNat ^ y % G.p : Nat) : Int)

def ClientSharedSecret (G : DhGroup) (x : Nat) (f : Int) : Int := ((f.toNat ^ x % G.p : Nat) : Int)

/-- The rule on DH messages in the exchange: a client sends KEXDH_INIT with
e in range; a server rejects an out-of-range e (the key exchange fails) and
sends KEXDH_REPLY with f in range; a client rejects an out-of-range f. -/
def DhSendValid (G : DhGroup) : Msg → Prop
  | .kexdhInit e => dhValueOk G e
  | .kexdhReply _ f _ => dhValueOk G f
  | _ => True

def DhMustReject (G : DhGroup) : Msg → Bool
  | .kexdhInit e => !dhValueOk G e
  | .kexdhReply _ f _ => !dhValueOk G f
  | _ => false

/-- The exchange hash input: "string V_C, the client's identification string
(CR and LF excluded); string V_S; string I_C, the payload of the client's
SSH_MSG_KEXINIT; string I_S; string K_S, the host key; mpint e; mpint f;
mpint K". -/
def exchangeHashInput (vC vS iC iS kS : Bytes) (e f K : Int) : Bytes :=
  encStr vC ++ encStr vS ++ encStr iC ++ encStr iS ++ encStr kS ++
  encMpint e ++ encMpint f ++ encMpint K

/-- H = HASH(...), HASH being SHA-1 for both methods (§8.1, §8.2). -/
def exchangeHash (hash : Bytes → Bytes) (vC vS : Ident) (iC iS kS : Bytes) (e f K : Int) : Bytes :=
  hash (exchangeHashInput (identBody vC) (identBody vS) iC iS kS e f K)

/-- Step 2 and the KEXDH_REPLY format: S "computes K = e^y mod p, H =
hash(V_C || V_S || I_C || I_S || K_S || e || f || K) ..., and signature s on
H with its private host key. S sends (K_S || f || s)". K_S is "S's public
host key", here `ownHostKey`, in the format of the negotiated host key
algorithm `hostKeyAlg`, and s is a §6.6 signature in that algorithm's format
which verifies under K_S ("The signature algorithm MUST be applied over H,
not the original data"). HASH is SHA-1 for both DH methods (§8.1, §8.2).
`iC` and `iS` are the KEXINIT payloads exactly as exchanged, message number
byte included ("I_C, the payload of the client's SSH_MSG_KEXINIT"). `e` is
the received value and `y` the server's secret exponent. -/
def ServerKexdhReplyOk (P : Prims) (G : DhGroup) (vC vS : Ident) (iC iS : Bytes)
    (hostKeyAlg ownHostKey : Bytes) (e : Int) (y : Nat) : Msg → Prop
  | .kexdhReply kS f sig =>
    kS = ownHostKey ∧
    ∃ K, ServerDhOk G y e f K ∧
      SignatureVerifies P hostKeyAlg kS sig (exchangeHash P.sha1 vC vS iC iS kS e f K)
  | _ => False

/-- Step 3: "C verifies that K_S really is the host key for S (e.g., using
certificates or a local database). C is also allowed to accept the key
without verification" (`hostKeyTrusted` is the client's choice, possibly
constant TRUE); "C then computes K = f^x mod p, H = hash(V_C || V_S || I_C ||
I_S || K_S || e || f || K), and verifies the signature s on H", where `x`
and `e` are the client's own values. The client takes the keys into use
(sends NEWKEYS) only if this holds; otherwise the key exchange fails. -/
def ClientAcceptsReply (P : Prims) (hostKeyTrusted : Bytes → Bool) (G : DhGroup)
    (vC vS : Ident) (iC iS hostKeyAlg : Bytes) (x : Nat) (e : Int)
    (kS : Bytes) (f : Int) (sig : Bytes) : Prop :=
  dhValueOk G f ∧ hostKeyTrusted kS = true ∧
  SignatureVerifies P hostKeyAlg kS sig
    (exchangeHash P.sha1 vC vS iC iS kS e f (ClientSharedSecret G x f))

/-! ## RFC 4253 §7.2 key derivation -/

/-- Kn+1 = HASH(K || H || K1 || ... || Kn), "K is encoded as mpint". -/
def extendKey (hash : Bytes → Bytes) (K : Int) (H : Bytes) (need : Nat) : Nat → Bytes → Bytes
  | 0, acc => acc
  | fuel + 1, acc =>
    if need ≤ acc.length then acc
    else extendKey hash K H need fuel (acc ++ hash (encMpint K ++ H ++ acc))

/-- K1 = HASH(K || H || X || session_id), "K is encoded as mpint and 'A' as
byte and session_id as raw data"; "Key data MUST be taken from the beginning
of the hash output." -/
def deriveKey (hash : Bytes → Bytes) (K : Int) (H : Bytes) (X : UInt8) (sid : Bytes) (need : Nat) : Bytes :=
  (extendKey hash K H need need (hash (encMpint K ++ H ++ [X] ++ sid))).take need

/-- The six keys: "A" IV c→s, "B" IV s→c, "C" key c→s, "D" key s→c, "E"
integrity c→s, "F" integrity s→c. -/
def ivC2S := (65 : UInt8)
def ivS2C := (66 : UInt8)
def encKeyC2S := (67 : UInt8)
def encKeyS2C := (68 : UInt8)
def macKeyC2S := (69 : UInt8)
def macKeyS2C := (70 : UInt8)

/-! ## RFC 4253 §6.2-§6.4, §7.2, §7.3: algorithms, keys and key epochs -/

/-- §6.3 ciphers. `cbc b keyLen` is block algorithm `b` in CBC mode with a
`keyLen`-byte key. -/
inductive CipherAlg where
  | none
  | des3Cbc
  | cbc (b : BlockAlg) (keyLen : Nat)
  | arcfour
  deriving DecidableEq, Repr

/-- §6.3 cipher names. Key lengths: "This requires 24 bytes of key data"
(3des-cbc); "Blowfish in CBC mode, with 128-bit keys"; twofish256-cbc /
"twofish-cbc" ("alias for twofish256-cbc"), twofish192-cbc, twofish128-cbc;
aes256-cbc, aes192-cbc, aes128-cbc; serpent256-cbc, serpent192-cbc,
serpent128-cbc; "arcfour ... with 128-bit keys"; "cast128-cbc ... with a
128-bit key"; idea-cbc (IDEA's key is 128 bits by its definition). -/
def cipherAlgOf (n : Bytes) : Option CipherAlg :=
  if n = nm "3des-cbc" then some .des3Cbc
  else if n = nm "blowfish-cbc" then some (.cbc .blowfish 16)
  else if n = nm "twofish256-cbc" ∨ n = nm "twofish-cbc" then some (.cbc .twofish 32)
  else if n = nm "twofish192-cbc" then some (.cbc .twofish 24)
  else if n = nm "twofish128-cbc" then some (.cbc .twofish 16)
  else if n = nm "aes256-cbc" then some (.cbc .aes 32)
  else if n = nm "aes192-cbc" then some (.cbc .aes 24)
  else if n = nm "aes128-cbc" then some (.cbc .aes 16)
  else if n = nm "serpent256-cbc" then some (.cbc .serpent 32)
  else if n = nm "serpent192-cbc" then some (.cbc .serpent 24)
  else if n = nm "serpent128-cbc" then some (.cbc .serpent 16)
  else if n = nm "arcfour" then some .arcfour
  else if n = nm "idea-cbc" then some (.cbc .idea 16)
  else if n = nm "cast128-cbc" then some (.cbc .cast128 16)
  else if n = nm "none" then some .none
  else none

/-- The block size used for packet alignment (§6: "a multiple of the cipher
block size or 8, whichever is larger"); a stream cipher and "none" have no
block size above 8. -/
def CipherAlg.framingBlock : CipherAlg → Nat
  | .none => 8
  | .des3Cbc => 8
  | .cbc b _ => b.blockLen
  | .arcfour => 8

/-- Encryption key length in bytes (`deriveKey` takes this many). -/
def CipherAlg.keyLen : CipherAlg → Nat
  | .none => 0
  | .des3Cbc => 24
  | .cbc _ k => k
  | .arcfour => 16

/-- IV length in bytes: one block for CBC ("there is only one initialization
vector" for 3des-cbc, of its 8-byte block); none for a stream cipher. -/
def CipherAlg.ivLen : CipherAlg → Nat
  | .none => 0
  | .des3Cbc => 8
  | .cbc b _ => b.blockLen
  | .arcfour => 0

def xorBytes (a b : Bytes) : Bytes := List.zipWith (· ^^^ ·) a b

/-- Cut into `n`-byte blocks (structural on a fuel bound). -/
def chunks (n : Nat) : Nat → Bytes → List Bytes
  | 0, _ => []
  | fuel + 1, d => if d.isEmpty then [] else d.take n :: chunks n fuel (d.drop n)

def blocksOf (n : Nat) (d : Bytes) : List Bytes := chunks n d.length d

/-- CBC: C_i = E(P_i xor C_(i-1)), C_0 = IV. -/
def cbcEncBlocks (E : Bytes → Bytes) : Bytes → List Bytes → Bytes
  | _, [] => []
  | prev, p :: ps => let c := E (xorBytes p prev); c ++ cbcEncBlocks E c ps

/-- CBC decryption: P_i = D(C_i) xor C_(i-1). -/
def cbcDecBlocks (D : Bytes → Bytes) : Bytes → List Bytes → Bytes
  | _, [] => []
  | prev, c :: cs => xorBytes (D c) prev ++ cbcDecBlocks D c cs

/-- 3des-cbc: "three-key triple-DES (encrypt-decrypt-encrypt), where the first
8 bytes of the key are used for the first encryption, the next 8 bytes for the
decryption, and the following 8 bytes for the final encryption". -/
def des3Enc (P : Prims) (key block : Bytes) : Bytes :=
  P.blockEnc .des ((key.drop 16).take 8)
    (P.blockDec .des ((key.drop 8).take 8) (P.blockEnc .des (key.take 8) block))

def des3Dec (P : Prims) (key block : Bytes) : Bytes :=
  P.blockDec .des (key.take 8)
    (P.blockEnc .des ((key.drop 8).take 8) (P.blockDec .des ((key.drop 16).take 8) block))

/-- The cipher of one epoch and direction, over its whole stream ("The
encrypted data in all packets sent in one direction SHOULD be considered a
single data stream. For example, initialization vectors SHOULD be passed from
the end of one packet to the beginning of the next packet"). 3des-cbc uses
outer chaining: CBC around the EDE block function, one IV ("To implement CBC
mode, outer chaining MUST be used"). ARCFOUR XORs the key stream. -/
def CipherAlg.cipher (P : Prims) (key iv : Bytes) : CipherAlg → Cipher
  | .none => Cipher.none
  | .des3Cbc =>
    ⟨fun d => cbcEncBlocks (des3Enc P key) iv (blocksOf 8 d),
     fun d => cbcDecBlocks (des3Dec P key) iv (blocksOf 8 d)⟩
  | .cbc b _ =>
    ⟨fun d => cbcEncBlocks (P.blockEnc b key) iv (blocksOf b.blockLen d),
     fun d => cbcDecBlocks (P.blockDec b key) iv (blocksOf b.blockLen d)⟩
  | .arcfour =>
    ⟨fun d => xorBytes d (P.arcfourStream key d.length),
     fun d => xorBytes d (P.arcfourStream key d.length)⟩

/-- §6.4 MAC algorithms. -/
inductive MacAlg where
  | none | hmacSha1 | hmacSha1_96 | hmacMd5 | hmacMd5_96
  deriving DecidableEq, Repr

def macAlgOf (n : Bytes) : Option MacAlg :=
  if n = nm "hmac-sha1" then some .hmacSha1
  else if n = nm "hmac-sha1-96" then some .hmacSha1_96
  else if n = nm "hmac-md5" then some .hmacMd5
  else if n = nm "hmac-md5-96" then some .hmacMd5_96
  else if n = nm "none" then some .none
  else none

/-- Digest length: "hmac-sha1 (digest length = key length = 20)",
"hmac-sha1-96 (digest length = 12, key length = 20)", "hmac-md5 (digest
length = key length = 16)", "hmac-md5-96 (digest length = 12, key length =
16)"; "Initially, no MAC will be in effect, and its length MUST be zero". -/
def MacAlg.len : MacAlg → Nat
  | .none => 0
  | .hmacSha1 => 20
  | .hmacSha1_96 => 12
  | .hmacMd5 => 16
  | .hmacMd5_96 => 12

def MacAlg.keyLen : MacAlg → Nat
  | .none => 0
  | .hmacSha1 => 20
  | .hmacSha1_96 => 20
  | .hmacMd5 => 16
  | .hmacMd5_96 => 16

/-- HMAC as RFC 2104 §2 defines it, which RFC 4253 §6.4 names: with block
length B (64 bytes for SHA-1 and MD5), a key longer than B is first hashed,
then padded with zeros to B bytes; HMAC = H(K xor opad, H(K xor ipad, text))
with ipad = 0x36 and opad = 0x5C repeated B times. -/
def hmac (H : Bytes → Bytes) (B : Nat) (key text : Bytes) : Bytes :=
  let k := if B < key.length then H key else key
  let k0 := k ++ List.replicate (B - k.length) 0
  H (xorBytes k0 (List.replicate B 0x5C) ++ H (xorBytes k0 (List.replicate B 0x36) ++ text))

/-- "mac = MAC(key, sequence_number || unencrypted_packet)"; "The '*-n' MACs
use only the first n bits of the resulting value." -/
def MacAlg.compute (P : Prims) (key : Bytes) (seq : Nat) (unenc : Bytes) : MacAlg → Bytes
  | .none => []
  | .hmacSha1 => hmac P.sha1 64 key (macInput seq unenc)
  | .hmacSha1_96 => (hmac P.sha1 64 key (macInput seq unenc)).take 12
  | .hmacMd5 => hmac P.md5 64 key (macInput seq unenc)
  | .hmacMd5_96 => (hmac P.md5 64 key (macInput seq unenc)).take 12

/-- §6.2 compression methods. -/
inductive CompAlg where
  | none | zlib
  deriving DecidableEq, Repr

def compAlgOf (n : Bytes) : Option CompAlg :=
  if n = nm "none" then some .none else if n = nm "zlib" then some .zlib else none

/-- §6.2: "the 'payload' field (and only it) will be compressed"; "The
compression context is initialized after each key exchange, and is passed
from one packet to the next". `prevIn` / `prevOut` are the earlier payloads
of the same direction and key epoch and their compressed forms. -/
def CompressOk (P : Prims) : CompAlg → (prevIn prevOut : List Bytes) → (input out : Bytes) → Prop
  | .none, _, _, i, o => o = i
  | .zlib, pi, po, i, o => P.zlibOk pi po i o

inductive Dir where
  | c2s
  | s2c
  deriving DecidableEq, Repr

/-- What one key exchange produced (§7.2: "a shared secret K, and an exchange
hash H"), with the algorithms it negotiated. -/
structure KexOutput where
  neg : Negotiated
  K : Int
  H : Bytes

/-- §7.2 "Each key exchange method specifies a hash function ... The same hash
algorithm MUST be used in key derivation": SHA-1 for both DH methods (§8.1,
§8.2). -/
def kexHashOf (P : Prims) (kex : Bytes) : Option (Bytes → Bytes) :=
  match dhGroupOf kex with
  | some _ => some P.sha1
  | none => none

/-- The algorithms and keys a direction uses in one key epoch. -/
structure EpochState where
  cipher : CipherAlg
  mac : MacAlg
  comp : CompAlg
  iv : Bytes
  encKey : Bytes
  macKey : Bytes

/-- Epoch 0: cipher, MAC and compression "none" (§6: "Initially, no MAC will
be in effect"; §6.2, §6.3; the first key exchange starts in the clear). -/
def EpochState.initial : EpochState := ⟨.none, .none, .none, [], [], []⟩

def dirAlgNames (n : Negotiated) : Dir → Bytes × Bytes × Bytes
  | .c2s => (n.encC2S, n.macC2S, n.compC2S)
  | .s2c => (n.encS2C, n.macS2C, n.compS2C)

/-- §7.2: client to server uses "A" (initial IV), "C" (encryption key) and
"E" (integrity key); server to client uses "B", "D" and "F". -/
def dirLetters : Dir → UInt8 × UInt8 × UInt8
  | .c2s => (ivC2S, encKeyC2S, macKeyC2S)
  | .s2c => (ivS2C, encKeyS2C, macKeyS2C)

/-- The epoch after key exchange `k`, for direction `dir`, with session
identifier `sid`: the direction's negotiated cipher, MAC and compression, and
keys of exactly the lengths they need ("As many bytes as needed are taken from
the beginning of the hash value"). `none` for an algorithm outside RFC 4253. -/
def epochFromKex (P : Prims) (sid : Bytes) (dir : Dir) (k : KexOutput) : Option EpochState := do
  let hash ← kexHashOf P k.neg.kex
  let (cn, mn, zn) := dirAlgNames k.neg dir
  let c ← cipherAlgOf cn
  let m ← macAlgOf mn
  let z ← compAlgOf zn
  let (li, lk, lm) := dirLetters dir
  pure ⟨c, m, z, deriveKey hash k.K k.H li sid c.ivLen,
    deriveKey hash k.K k.H lk sid c.keyLen, deriveKey hash k.K k.H lm sid m.keyLen⟩

/-- Epoch n of a direction, given the outputs of the key exchanges so far in
order: epoch 0 is the initial state, epoch n+1 uses the n-th output (from 0).
The session identifier is H of the first exchange (§7.2: "Once computed, the
session identifier is not changed, even if keys are later re-exchanged"). -/
def epochAt (P : Prims) (dir : Dir) (kexes : List KexOutput) : Nat → Option EpochState
  | 0 => some EpochState.initial
  | n + 1 =>
    match kexes[n]?, kexes.head? with
    | some k, some k0 => epochFromKex P k0.H dir k
    | _, _ => none

def EpochState.framing (P : Prims) (s : EpochState) : Framing :=
  ⟨s.cipher.framingBlock, s.mac.len, fun seq unenc => s.mac.compute P s.macKey seq unenc⟩

def EpochState.cipherOf (P : Prims) (s : EpochState) : Cipher := s.cipher.cipher P s.encKey s.iv

/-- RFC 4253 §6.3, §6.4 table entries, checked. -/
example : cipherAlgOf (nm "3des-cbc") = some .des3Cbc ∧ CipherAlg.des3Cbc.keyLen = 24 ∧
    CipherAlg.des3Cbc.ivLen = 8 ∧ cipherAlgOf (nm "twofish-cbc") = some (.cbc .twofish 32) ∧
    cipherAlgOf (nm "aes128-cbc") = some (.cbc .aes 16) ∧
    (CipherAlg.cbc .aes 16).framingBlock = 16 ∧ cipherAlgOf (nm "aes128-ctr") = none := by decide
example : macAlgOf (nm "hmac-sha1-96") = some .hmacSha1_96 ∧ MacAlg.hmacSha1_96.len = 12 ∧
    MacAlg.hmacSha1_96.keyLen = 20 ∧ MacAlg.hmacMd5.len = 16 ∧ MacAlg.none.len = 0 := by decide
/-- The initial epoch frames as `Framing.initial`: block 8, no MAC. -/
example (P : Prims) : (EpochState.initial.framing P).blockSize = Framing.initial.blockSize ∧
    (EpochState.initial.framing P).macLen = Framing.initial.macLen := ⟨rfl, rfl⟩

/-- The packet-size limits of a receiver: largest uncompressed payload and
largest total packet. -/
structure Limits where
  payload : Nat
  total : Nat

/-- §6.1: "All implementations MUST be able to process packets with an
uncompressed payload length of 32768 bytes or less and a total packet size of
35000 bytes or less (including 'packet_length', 'padding_length', 'payload',
'random padding', and 'mac')". -/
def RecvLimits (L : Limits) : Prop := 32768 ≤ L.payload ∧ 35000 ≤ L.total

/-- What a sender may assume of its peer, unless "the identification string
indicates that the other party is able to process" more (§6.1). -/
def defaultPeerLimits : Limits := ⟨32768, 35000⟩

/-- The indices of the packets of epoch `e`. -/
def epochIdxs (payloads : List Bytes) (e : Nat) : List Nat :=
  (List.range payloads.length).filter (fun i => epochIdx payloads i = e)

def pick (l : List Bytes) (is : List Nat) : List Bytes := is.filterMap (l[·]?)

/-- The wire bytes `wire` of one direction carrying the uncompressed payloads
`payloads`, given the outputs `kexes` of the key exchanges and the limits `L`
of the receiver. For every packet i, in key epoch e = `epochIdx payloads i`:
* the epoch's algorithms and keys are `epochAt P dir kexes e` (§7.3);
* the payload is compressed with the epoch's method, its context starting
  fresh at the epoch (§6.2); the uncompressed payload is at most `L.payload`
  bytes (§6.1) and holds a message number;
* the packet is framed by `SendPacket` with the epoch's block size, MAC and
  MAC key over the compressed payload ("The 'packet_length' field and 'mac'
  will be computed from the compressed payload"), sequence number i mod 2^32
  (§6.4: "never reset"), and total size at most `L.total`;
and the wire is, epoch by epoch, the packets encrypted as one stream with the
epoch's cipher, key and IV, each followed by its unencrypted MAC ("Encryption
will be done after compression"). -/
def DirectionWire (P : Prims) (dir : Dir) (kexes : List KexOutput) (L : Limits)
    (payloads : List Bytes) (wire : Bytes) : Prop :=
  ∃ comp unencs macs : List Bytes,
    comp.length = payloads.length ∧ unencs.length = payloads.length ∧
    macs.length = payloads.length ∧
    (∀ i, i < payloads.length →
      ∃ s, epochAt P dir kexes (epochIdx payloads i) = some s ∧
        (let same := (List.range i).filter (fun j => epochIdx payloads j = epochIdx payloads i)
         CompressOk P s.comp (pick payloads same) (pick comp same)
           (payloads.getD i []) (comp.getD i [])) ∧
        payloads.getD i [] ≠ [] ∧ (payloads.getD i []).length ≤ L.payload ∧
        SendPacket (s.framing P) L.total (seqNo i) (comp.getD i []) (unencs.getD i [])
          (macs.getD i [])) ∧
    wire = ((List.range (epochIdx payloads payloads.length + 1)).map (fun e =>
      match epochAt P dir kexes e with
      | some s => wireOf (s.cipherOf P) (pick unencs (epochIdxs payloads e))
                    (pick macs (epochIdxs payloads e))
      | none => [])).flatten

/-- A sender's direction: its wire is a `DirectionWire` of the payloads it
sends, for the limits it may assume of the peer (`defaultPeerLimits` unless
it knows more). -/
def SendDirectionOk (P : Prims) (dir : Dir) (kexes : List KexOutput) (peer : Limits)
    (payloads : List Bytes) (wire : Bytes) : Prop :=
  DirectionWire P dir kexes peer payloads wire

/-- A receiver with limits `L` (`RecvLimits L`) that has read `wire` delivers
payloads `delivered` only if some prefix of the wire is a `DirectionWire` of
them (it switches keys on receiving NEWKEYS, since `epochIdx` counts the
received NEWKEYS payloads). -/
def RecvDirectionSound (P : Prims) (dir : Dir) (kexes : List KexOutput) (L : Limits)
    (wire : Bytes) (delivered : List Bytes) : Prop :=
  ∃ used rest, wire = used ++ rest ∧ DirectionWire P dir kexes L delivered used

/-- And it delivers every payload of every prefix that is one ("MUST be able
to process"). -/
def RecvDirectionComplete (P : Prims) (dir : Dir) (kexes : List KexOutput) (L : Limits)
    (wire : Bytes) (delivered : List Bytes) : Prop :=
  ∀ payloads used rest, wire = used ++ rest → DirectionWire P dir kexes L payloads used →
    payloads <+: delivered

/-! ## RFC 4253 §10 service request -/

/-- "If the server rejects the service request, it SHOULD send an appropriate
SSH_MSG_DISCONNECT message and MUST disconnect. ... If the server supports
the service (and permits the client to use it), it MUST respond with" a
SERVICE_ACCEPT carrying the same name. -/
inductive ServiceOutcome where
  | accept (reply : Msg)
  | disconnect
  deriving DecidableEq, Repr

def ServiceReplyOk (supported : Bytes → Bool) (name : Bytes) : ServiceOutcome → Prop
  | .accept reply => supported name ∧ reply = .serviceAccept name
  | .disconnect => ¬ supported name

def serviceUserauth : Bytes := nm "ssh-userauth"
def serviceConnection : Bytes := nm "ssh-connection"

/-! ## RFC 4252 authentication -/

/-- RFC 4252 §7: the data signed for "publickey": "string session identifier,
byte SSH_MSG_USERAUTH_REQUEST, string user name, string service name,
string 'publickey', boolean TRUE, string public key algorithm name, string
public key to be used for authentication". -/
def publickeySignedData (sid user service alg key : Bytes) : Bytes :=
  encStr sid ++ [50] ++ encStr user ++ encStr service ++ encStr (nm "publickey") ++
  encBool true ++ encStr alg ++ encStr key

/-- RFC 4252 §9: the data signed for "hostbased". -/
def hostbasedSignedData (sid user service alg hostKey hostName clientUser : Bytes) : Bytes :=
  encStr sid ++ [50] ++ encStr user ++ encStr service ++ encStr (nm "hostbased") ++
  encStr alg ++ encStr hostKey ++ encStr hostName ++ encStr clientUser

/-- The server's knowledge about users, keys and passwords. -/
structure AuthPolicy where
  userExists : Bytes → Bool
  serviceExists : Bytes → Bool
  /-- Whether the methods that have succeeded, in order, for this user and
  service complete the authentication (RFC 4252 §5.1: SUCCESS "is not sent
  after each step in a multi-method authentication sequence, but only when
  the authentication is complete"). `enough user service []` means "no
  authentication is needed for the user" (§5.2). -/
  enough : (user service : Bytes) → List Bytes → Bool
  /-- "the key is a valid authenticator for the user". -/
  keyAuthorized : (user alg key : Bytes) → Bool
  /-- signature verification by the named public key algorithm. -/
  verify : (alg key sig data : Bytes) → Bool
  passwordCorrect : (user pw : Bytes) → Bool
  passwordExpired : (user : Bytes) → Bool
  /-- whether the server accepts a new password (§8 change). -/
  newPasswordAcceptable : (user new : Bytes) → Bool
  /-- "the host key actually belongs to the client host named in the message,
  that the given user on that host is allowed to log in". -/
  hostbasedAuthorized : (user alg hostKey hostName clientUser : Bytes) → Bool
  /-- Whether the server implements a method outside this spec (`.other`). -/
  supportsOther : Bytes → Bool
  /-- Whether the server can flush accumulated authentication state (§5). -/
  canFlush : Bool

/-- RFC 4252 §5.1 FAILURE: "The value of 'partial success' MUST be TRUE if
the authentication request to which this is a response was successful. It
MUST be FALSE if the request was not successfully processed." §5.2: "none"
"MUST NOT be listed as supported by the server". -/
def isFailure (partialSuccess : Bool) : Msg → Prop
  | .userauthFailure l p => p = partialSuccess ∧ nm "none" ∉ l
  | _ => False

def isPartial : Msg → Bool
  | .userauthFailure _ true => true
  | _ => false

def methodName : AuthMethod → Bytes
  | .methodNone => nm "none"
  | .publickeyQuery .. | .publickeySigned .. => nm "publickey"
  | .password _ | .passwordChange .. => nm "password"
  | .hostbased .. => nm "hostbased"
  | .other n _ => n

/-- The reply message a server may give to one USERAUTH_REQUEST (RFC 4252
§5-§9), given the methods `acc` that have already succeeded for this user and
service. `sid` is the session identifier. In every case: "if the service does
not exist, authentication MUST NOT be accepted" and "if the 'user name' does
not exist, the authentication request MUST NOT be accepted" (neither SUCCESS
nor a partial success; the server "MAY send a bogus list of acceptable
authentication 'method name' values"). A method that succeeds is answered
with SUCCESS if that completes the authentication and with FAILURE with
partial success TRUE otherwise (§5.1). -/
def MethodReplyAllowed (P : AuthPolicy) (sid : Bytes) (acc : List Bytes) (user service : Bytes)
    (m : AuthMethod) (reply : Msg) : Prop :=
  let known := P.userExists user = true ∧ P.serviceExists service = true
  let succeeded :=
    if P.enough user service (acc ++ [methodName m]) then reply = .userauthSuccess
    else isFailure true reply
  ((reply = .userauthSuccess ∨ isPartial reply = true) → known) ∧
  match m with
  -- §5.2: "If no authentication is needed for the user, the server MUST
  -- return SSH_MSG_USERAUTH_SUCCESS. Otherwise, the server MUST return
  -- SSH_MSG_USERAUTH_FAILURE".
  | .methodNone =>
    if known ∧ P.enough user service acc = true then reply = .userauthSuccess
    else isFailure false reply
  -- §7: "The server MUST respond to this message with either
  -- SSH_MSG_USERAUTH_FAILURE or with" PK_OK echoing the algorithm and blob.
  | .publickeyQuery alg blob => isFailure false reply ∨ reply = .userauthPkOk alg blob
  -- §7: the method succeeds iff the key is acceptable and the signature is
  -- correct.
  | .publickeySigned alg key sig =>
    if known ∧ P.keyAuthorized user alg key = true ∧
       P.verify alg key sig (publickeySignedData sid user service alg key) = true
    then succeeded else isFailure false reply
  -- §8: "the server MUST NOT allow an expired password to be used for
  -- authentication"; it SHOULD answer an expired password with
  -- PASSWD_CHANGEREQ.
  | .password pw =>
    if P.passwordExpired user then
      isFailure false reply ∨ ∃ p l, reply = .userauthPasswdChangereq p l
    else if known ∧ P.passwordCorrect user pw = true then succeeded
    else isFailure false reply
  -- §8 change: changed (the method succeeded), FAILURE without partial
  -- success ("Either password changing was not supported, or the old password
  -- was bad"), or PASSWD_CHANGEREQ ("the new password was not acceptable").
  | .passwordChange old new =>
    if known ∧ P.passwordCorrect user old = true then
      if P.newPasswordAcceptable user new then succeeded ∨ isFailure false reply
      else (∃ p l, reply = .userauthPasswdChangereq p l) ∨ isFailure false reply
    else isFailure false reply
  -- §9: host key ownership, user permission and signature.
  | .hostbased alg key host cuser sig =>
    if known ∧ P.hostbasedAuthorized user alg key host cuser = true ∧
       P.verify alg key sig (hostbasedSignedData sid user service alg key host cuser) = true
    then succeeded else isFailure false reply
  -- §5: "the server SHOULD simply reject requests that it does not
  -- recognize", and §5.1 "If the server rejects the authentication request,
  -- it MUST respond with SSH_MSG_USERAUTH_FAILURE". A method the server
  -- implements outside this spec ends with SUCCESS (only if that completes
  -- the authentication) or FAILURE; its method-specific messages 60-79 are
  -- not final replies.
  | .other n _ =>
    if P.supportsOther n then
      (reply = .userauthSuccess → P.enough user service (acc ++ [n]) = true) ∧
      (reply = .userauthSuccess ∨ isFailure true reply ∨ isFailure false reply)
    else isFailure false reply

/-- What the server did with one received USERAUTH_REQUEST. -/
inductive AuthOutcome where
  /-- Its final reply (FAILURE, SUCCESS, PK_OK or PASSWD_CHANGEREQ), sent at
  trace position `pos`. -/
  | reply (pos : Nat) (m : Msg)
  /-- "A request that requires further messages to be exchanged will be
  aborted by a subsequent request"; "A SSH_MSG_USERAUTH_FAILURE message MUST
  NOT be sent for an aborted method". -/
  | aborted
  /-- The server disconnected. -/
  | disconnected
  /-- Received after SUCCESS was sent: "any further authentication requests
  received after that SHOULD be silently ignored". -/
  | ignored
  deriving DecidableEq, Repr

def AuthOutcome.replyAt : AuthOutcome → Option (Nat × Msg)
  | .reply p m => some (p, m)
  | _ => none

/-- The server's authentication state: the user and service of the previous
request, the methods that have succeeded since the state was last flushed,
and whether SUCCESS has been sent. -/
structure AuthState where
  prev : Option (Bytes × Bytes)
  acc : List Bytes
  done : Bool

def AuthState.start : AuthState := ⟨none, [], false⟩

/-- One request in the server's authentication sequence (RFC 4252 §5, §5.1):
* "The 'user name' and 'service name' are repeated in every new
  authentication attempt, and MAY change. The server implementation ... MUST
  flush any accumulated authentication states if they change. If it is unable
  to flush an authentication state, it MUST disconnect if the 'user name' or
  'service name' changes";
* a DISCONNECT is allowed at any request (RFC 4253 §11: "Either party may
  send any of the following messages at any time"; RFC 4252 §5 "If the
  requested service is not available, the server MAY disconnect immediately
  or at any later time", "If the requested 'user name' does not exist, the
  server MAY disconnect");
* "SSH_MSG_USERAUTH_SUCCESS MUST be sent only once": after it, a request is
  ignored or rejected, never accepted again;
* otherwise the reply follows `MethodReplyAllowed`. -/
def ServerAuthStep (P : AuthPolicy) (sid : Bytes) (st : AuthState) (user service : Bytes)
    (m : AuthMethod) (o : AuthOutcome) (st' : AuthState) : Prop :=
  let changed : Bool := st.prev.isSome && st.prev != some (user, service)
  let mustDisconnect : Bool := changed && !P.canFlush
  let acc := if changed then [] else st.acc
  match o with
  | .disconnected => st' = st
  | .ignored => st.done = true ∧ st' = st
  | .aborted =>
    mustDisconnect = false ∧ st.done = false ∧ st' = ⟨some (user, service), acc, false⟩
  | .reply _ r =>
    mustDisconnect = false ∧
    if st.done then (∃ l p, r = .userauthFailure l p) ∧ st' = st
    else
      MethodReplyAllowed P sid acc user service m r ∧
      st' = ⟨some (user, service),
        (if r = .userauthSuccess ∨ isPartial r = true then acc ++ [methodName m] else acc),
        decide (r = .userauthSuccess)⟩

def AuthStepsOk (P : AuthPolicy) (sid : Bytes) :
    AuthState → List (Bytes × Bytes × AuthMethod) → List AuthOutcome → Prop
  | _, _, [] => True
  | _, [], _ :: _ => False
  | st, (u, s, m) :: rs, o :: os => ∃ st', ServerAuthStep P sid st u s m o st' ∧ AuthStepsOk P sid st' rs os

/-- The USERAUTH_REQUESTs in a server's trace, with their positions. -/
def authRequestsRecv (t : Trace) : List (Nat × Bytes × Bytes × AuthMethod) :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .recv _ (.userauthRequest u s m) _ => some (i, u, s, m)
    | _ => none)

def isAuthFinal : Msg → Bool
  | .userauthFailure .. | .userauthSuccess | .userauthPkOk .. | .userauthPasswdChangereq .. => true
  | _ => false

/-- The final authentication replies a server sent, with their positions. -/
def authFinalsSent (t : Trace) : List (Nat × Msg) :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .send m => if isAuthFinal m then some (i, m) else none
    | _ => none)

/-- A method-specific message (60-79, RFC 4252 §6) sent at position j. -/
def isMethodSpecificSendAt (t : Trace) (j : Nat) : Bool :=
  match t[j]? with
  | some (.send m) => 60 ≤ msgNum m && msgNum m ≤ 79
  | _ => false

/-- The server's authentication sequence with outcomes `outs` for its first
requests (RFC 4252 §5, §5.1):
* the final replies in the trace are exactly the outcomes' replies, in
  request order: one per request, no FAILURE for an aborted method;
* "The server MUST process each request completely and acknowledge any failed
  requests with a SSH_MSG_USERAUTH_FAILURE message before processing the next
  request": a request's reply comes after it and before the next request is
  processed;
* a request is aborted only if it "requires further messages to be
  exchanged" (a method outside this spec that the server implements, which
  has sent method-specific messages) and a later request arrives, in which
  case "the server MUST abandon the previous authentication attempt and
  continue with the new one";
* a disconnect is the last outcome and the server sends nothing after it but
  a DISCONNECT;
* each step follows `ServerAuthStep` from the start state. -/
def ServerAuthTraceWith (P : AuthPolicy) (sid : Bytes) (t : Trace) (outs : List AuthOutcome) : Prop :=
  let reqs := authRequestsRecv t
  outs.length ≤ reqs.length ∧
  outs.filterMap AuthOutcome.replyAt = authFinalsSent t ∧
  (∀ (k : Nat) p m, outs[k]? = some (.reply p m) →
    ∃ q u s a, reqs[k]? = some (q, u, s, a) ∧ q < p ∧
      ∀ q' u' s' a', reqs[k + 1]? = some (q', u', s', a') → p < q') ∧
  (∀ (k : Nat), outs[k]? = some .aborted →
    ∃ q u s n f q' u' s' a', reqs[k]? = some (q, u, s, .other n f) ∧ P.supportsOther n = true ∧
      reqs[k + 1]? = some (q', u', s', a') ∧
      ∃ j, q < j ∧ j < q' ∧ isMethodSpecificSendAt t j = true) ∧
  (∀ (k : Nat), outs[k]? = some .disconnected →
    k + 1 = outs.length ∧ ∃ q u s a, reqs[k]? = some (q, u, s, a) ∧
      ∀ j, q < j → j < t.length → isDisconnectSendAt t j = true) ∧
  AuthStepsOk P sid AuthState.start (reqs.map (fun (_, u, s, a) => (u, s, a))) outs

def ServerAuthTraceOk (P : AuthPolicy) (sid : Bytes) (t : Trace) : Prop :=
  ∃ outs, ServerAuthTraceWith P sid t outs

/-- And every request has an outcome by the time the server can only wait for
input. -/
def ServerAuthComplete (P : AuthPolicy) (sid : Bytes) (T : Party) : Prop :=
  ∀ t, Idle T t → ∃ outs, ServerAuthTraceWith P sid t outs ∧ outs.length = (authRequestsRecv t).length

/-- A server authentication message (51, 52, or method-specific 60-79). -/
def isAuthResponse (m : Msg) : Bool :=
  msgNum m = 51 || msgNum m = 52 || (60 ≤ msgNum m && msgNum m ≤ 79)

def authRequestSendPositions (t : Trace) : List Nat :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .send (.userauthRequest ..) => some i
    | _ => none)

/-- RFC 4252 §5.1: "A client MUST NOT send a subsequent request if it has not
received a response from the server for a previous request." Between two
consecutive requests the client has received an authentication message from
the server. (The same paragraph also says "The client MAY send several
authentication requests without waiting for responses from previous
requests"; the MUST NOT is the rule a client follows, and the server rule
above covers clients that do not.) -/
def ClientAuthTraceOk (t : Trace) : Prop :=
  ∀ (k : Nat) i j, (authRequestSendPositions t)[k]? = some i →
    (authRequestSendPositions t)[k + 1]? = some j →
    ∃ p s m h, i < p ∧ p < j ∧ t[p]? = some (Ev.recv s m h) ∧ isAuthResponse m = true

/-- The position of the request that resulted in SUCCESS: the last request
the server processed before it sent SUCCESS (it processes each request
completely before the next). -/
def successRequestPos (t : Trace) : Option Nat :=
  match (authFinalsSent t).find? (fun (_, m) => m == .userauthSuccess) with
  | some (p, _) => ((authRequestsRecv t).filter (fun r => r.1 < p)).getLast?.map (·.1)
  | none => none

/-- RFC 4252 §6: "Message numbers of 80 and higher are reserved for protocols
running after this authentication protocol, so receiving one of them before
authentication is complete is an error, to which the server MUST respond by
disconnecting"; §5.1: "Any non-authentication messages sent by the client
after the request that resulted in SSH_MSG_USERAUTH_SUCCESS being sent MUST
be passed to the service being run on top of this protocol. Such messages
can be identified by their message numbers". A message the service does not
recognize is answered with UNIMPLEMENTED (RFC 4253 §11.4). -/
def ServerAuthGateOk (t : Trace) : Prop :=
  ∀ (i : Nat) s m h, t[i]? = some (Ev.recv s m h) → 80 ≤ msgNum m →
    let afterSuccess := match successRequestPos t with
      | some q => decide (q < i)
      | none => false
    if afterSuccess then
      h = Handling.processed ∨ ((∃ n b, m = .unrecognized n b) ∧ h = Handling.ignored)
    else
      h = Handling.refused .beforeAuth ∧
      ∀ j, i < j → j < t.length → (∃ m', t[j]? = some (Ev.send m')) → isDisconnectSendAt t j = true

/-- RFC 4252 §5.4: a banner is sent "after this authentication protocol
starts and before authentication is successful". -/
def BannerBeforeSuccess (serverSent : List Msg) : Prop :=
  ∀ i j : Nat, serverSent[i]? = some Msg.userauthSuccess →
    (∃ m l, serverSent[j]? = some (Msg.userauthBanner m l)) → j < i

/-! ## RFC 4254 connection protocol rules -/

/-- RFC 4254 §4: "The recipient will respond to this message with
SSH_MSG_REQUEST_SUCCESS or SSH_MSG_REQUEST_FAILURE if 'want reply' is TRUE";
"If the recipient does not recognize or support the request, it simply
responds with SSH_MSG_REQUEST_FAILURE"; "replies to SSH_MSG_GLOBAL_REQUESTS
MUST be sent in the same order as the corresponding request messages". The
k-th reply sent answers the k-th received request with want reply TRUE. -/
def wantReplyGlobals (received : List Msg) : List GlobalReq :=
  received.filterMap (fun m => match m with
    | .globalRequest true r => some r
    | _ => none)

def globalReplies (sent : List Msg) : List Msg :=
  sent.filter (fun m => match m with | .requestSuccess _ | .requestFailure => true | _ => false)

/-- The reply's content: tcpip-forward with port 0 is answered on success with
"uint32 port that was bound on the server"; otherwise "there is no
response-specific data" for the two forwarding requests. -/
def GlobalReplyContentOk (supported : GlobalReq → Bool) (r : GlobalReq) : Msg → Prop
  | .requestFailure => True
  | .requestSuccess d =>
    supported r ∧
    match r with
    | .tcpipForward _ 0 => ∃ p : UInt32, d = encU32 p
    | .tcpipForward _ _ => d = []
    | .cancelTcpipForward _ _ => d = []
    | .other _ _ => True
  | _ => False

def GlobalRepliesOk (supported : GlobalReq → Bool) (received sent : List Msg) : Prop :=
  (globalReplies sent).length ≤ (wantReplyGlobals received).length ∧
  ∀ (i : Nat) r m, (wantReplyGlobals received)[i]? = some r → (globalReplies sent)[i]? = some m →
    GlobalReplyContentOk supported r m

/-- Over a party's trace: at every point the replies sent so far follow
`GlobalRepliesOk` for the requests received so far, so a reply never precedes
its request. -/
def GlobalRepliesTraceOk (supported : GlobalReq → Bool) (t : Trace) : Prop :=
  ∀ n, n ≤ t.length → GlobalRepliesOk supported (recvMsgs (t.take n)) (sentMsgs (t.take n))

/-- "The recipient will respond to this message with SSH_MSG_REQUEST_SUCCESS
or SSH_MSG_REQUEST_FAILURE if 'want reply' is TRUE": every such request has
its reply by the time the party can only wait for input. -/
def GlobalRepliesComplete (T : Party) : Prop :=
  ∀ t, Idle T t → (globalReplies (sentMsgs t)).length = (wantReplyGlobals (recvMsgs t)).length

/-- RFC 4254 §5.1: the result of a channel open. -/
inductive OpenReply where
  | confirm (m : Msg)
  | fail (m : Msg)
  deriving DecidableEq, Repr

/-- What the opener's local state says about forwarding it asked for. -/
structure ForwardState where
  x11Requested : Bool
  /-- ports for which this side requested remote forwarding (tcpip-forward). -/
  forwardedPorts : List UInt32

/-- RFC 4254 §5.1, §6.3.2, §7.2 rules on the reply to a CHANNEL_OPEN with
sender channel `sender`:
* the confirmation's 'recipient channel' "is the channel number given in the
  original open request", and so is the failure's;
* standard channel types define no type-specific confirmation data;
* "Implementations MUST reject any X11 channel open requests if they have
  not requested X11 forwarding";
* forwarded-tcpip: "Implementations MUST reject these messages unless they
  have previously requested a remote TCP/IP port forwarding with the given
  port number";
* an unknown channel type: "the 'reason code' MUST be 0x00000003". -/
def OpenReplyOk (known : Bytes → Bool) (fs : ForwardState) (sender : UInt32) (t : ChanType) : OpenReply → Prop
  | .confirm m =>
    (∃ s w mp d, m = .channelOpenConfirmation sender s w mp d ∧
      (match t with | .other _ _ => True | _ => d = [])) ∧
    (match t with
     | .x11 .. => fs.x11Requested
     | .forwardedTcpip _ p _ _ => p ∈ fs.forwardedPorts
     | .other name _ => known name
     | _ => True)
  | .fail m =>
    ∃ c d l, m = .channelOpenFailure sender c d l ∧
      (match t with
       | .other name _ => ¬ known name → c = SSH_OPEN_UNKNOWN_CHANNEL_TYPE
       | _ => True)

/-- One channel's flow-control and close state, from one side's view. -/
structure ChanState where
  /-- bytes this side may still send (the peer's window). -/
  sendWindow : Nat
  /-- the peer's maximum packet size. -/
  peerMaxPacket : Nat
  /-- bytes the peer may still send (this side's window). -/
  recvWindow : Nat
  sentEof : Bool
  sentClose : Bool
  recvClose : Bool
  deriving DecidableEq, Repr

/-- RFC 4254 §5.2: "The maximum amount of data allowed is determined by the
maximum packet size for the channel, and the current window size, whichever
is smaller. The window size is decremented by the amount of data sent."
Extended data "consumes the same window as ordinary data". §5.3: EOF means
"a party will no longer send more data to a channel". EOF, CLOSE, requests
and their replies do not consume window space. -/
def MaySendData (st : ChanState) (n : Nat) : Prop :=
  n ≤ st.sendWindow ∧ n ≤ st.peerMaxPacket ∧ ¬ st.sentEof

/-- RFC 4254 §5.2: "The window MUST NOT be increased above 2^32 - 1 bytes." -/
def MaySendWindowAdjust (st : ChanState) (k : Nat) : Prop := st.recvWindow + k ≤ 2 ^ 32 - 1

/-- RFC 4254 §5.2: a received WINDOW_ADJUST adds to the send window
("Implementations MUST correctly handle window sizes of up to 2^32 - 1
bytes"). -/
def onRecvWindowAdjust (st : ChanState) (k : Nat) : ChanState :=
  { st with sendWindow := st.sendWindow + k }

def onSendData (st : ChanState) (n : Nat) : ChanState :=
  { st with sendWindow := st.sendWindow - n }

/-- RFC 4254 §5.2: received data reduces this side's window; "Both parties MAY
ignore all extra data sent after the allowed window is empty": data beyond
the window may be dropped or kept. -/
def RecvDataAllowed (st : ChanState) (n : Nat) (kept : Nat) : Prop :=
  (n ≤ st.recvWindow ∧ kept = n) ∨ (st.recvWindow < n ∧ st.recvWindow ≤ kept ∧ kept ≤ n)

def onRecvData (st : ChanState) (n : Nat) : ChanState :=
  { st with recvWindow := st.recvWindow - n }

/-- RFC 4254 §5.3: "Upon receiving this message, a party MUST send back an
SSH_MSG_CHANNEL_CLOSE unless it has already sent this message for the
channel." -/
def MustSendClose (st : ChanState) : Bool := st.recvClose && !st.sentClose

/-- RFC 4254 §5.3: "The channel is considered closed for a party when it has
both sent and received SSH_MSG_CHANNEL_CLOSE, and the party may then reuse
the channel number." -/
def MayReuseChannelNumber (st : ChanState) : Bool := st.sentClose && st.recvClose

/-- RFC 4254 §5.4: replies to channel requests on one channel. "If 'want
reply' is FALSE, no response will be sent"; otherwise SUCCESS, FAILURE or a
request-specific continuation; an unrecognized or unsupported request gets
FAILURE; "replies that relate to the same channel MUST also be replied to in
the right order". `received` are the requests received on this channel,
`sent` the SUCCESS / FAILURE replies sent on it. -/
def wantReplyChanReqs (received : List Msg) : List ChanReq :=
  received.filterMap (fun m => match m with
    | .channelRequest _ true q => some q
    | _ => none)

def chanReplies (sent : List Msg) : List Msg :=
  sent.filter (fun m => match m with | .channelSuccess _ | .channelFailure _ => true | _ => false)

def ChanRepliesOk (supported : ChanReq → Bool) (received sent : List Msg) : Prop :=
  (chanReplies sent).length ≤ (wantReplyChanReqs received).length ∧
  ∀ (i : Nat) q m, (wantReplyChanReqs received)[i]? = some q → (chanReplies sent)[i]? = some m →
    (∀ r, m = Msg.channelSuccess r → supported q)

/-- RFC 4254 §5.1: at trace position `b` a channel is open with local number
`c` and peer number `pc`: this party sent CHANNEL_OPEN with sender channel c
and received the confirmation with recipient c and sender pc, or received
CHANNEL_OPEN with sender channel pc and sent the confirmation with recipient
pc and sender c. -/
def ChannelBoundAt (t : Trace) (c pc : UInt32) (b : Nat) : Prop :=
  (∃ i w mp ty s w' mp' d h, i < b ∧ t[i]? = some (Ev.send (.channelOpen c w mp ty)) ∧
    t[b]? = some (Ev.recv s (.channelOpenConfirmation c pc w' mp' d) h)) ∨
  (∃ i s w mp ty h w' mp' d, i < b ∧ t[i]? = some (Ev.recv s (.channelOpen pc w mp ty) h) ∧
    t[b]? = some (Ev.send (.channelOpenConfirmation pc c w' mp' d)))

/-- The events of a channel's life: up to and including the point where this
party has both sent and received CHANNEL_CLOSE (§5.3: then "the party may
reuse the channel number"). -/
def untilClosed (c pc : UInt32) : Bool → Bool → List Ev → List Ev
  | _, _, [] => []
  | sent, recvd, e :: r =>
    let sent' := sent || e == Ev.send (.channelClose pc)
    let recvd' := recvd || (match e with | .recv _ (.channelClose x) _ => x == c | _ => false)
    if sent' && recvd' then [e] else e :: untilClosed c pc sent' recvd' r

def chanLife (t : Trace) (c pc : UInt32) (b : Nat) : List Ev := untilClosed c pc false false (t.drop (b + 1))

/-- The want-reply requests received on the channel and the SUCCESS / FAILURE
replies sent on it, during its life. -/
def chanRequestsIn (es : List Ev) (c : UInt32) : List Msg :=
  (recvMsgs es).filter (fun m => match m with | .channelRequest r _ _ => r == c | _ => false)

def chanRepliesIn (es : List Ev) (pc : UInt32) : List Msg :=
  (sentMsgs es).filter (fun m => match m with
    | .channelSuccess r | .channelFailure r => r == pc
    | _ => false)

def chanCloseIn (es : List Ev) (c pc : UInt32) : Bool :=
  es.any (fun e => match e with
    | .send (.channelClose r) => r == pc
    | .recv _ (.channelClose r) _ => r == c
    | _ => false)

/-- Over a party's trace, for every open channel: at every point the replies
sent on it so far follow `ChanRepliesOk` for the requests received on it so
far. -/
def ChanRepliesTraceOk (supported : ChanReq → Bool) (t : Trace) : Prop :=
  ∀ c pc b, ChannelBoundAt t c pc b → ∀ n, b < n → n ≤ t.length →
    ChanRepliesOk supported (chanRequestsIn (chanLife (t.take n) c pc b) c)
      (chanRepliesIn (chanLife (t.take n) c pc b) pc)

/-- §5.4 "If 'want reply' is FALSE, no response will be sent to the request.
Otherwise, the recipient responds": when the party can only wait for input,
every want-reply request on a channel that neither side has closed has its
reply. -/
def ChanRepliesComplete (T : Party) : Prop :=
  ∀ t, Idle T t → ∀ c pc b, ChannelBoundAt t c pc b → chanCloseIn (chanLife t c pc b) c pc = false →
    (chanReplies (chanRepliesIn (chanLife t c pc b) pc)).length =
      (wantReplyChanReqs (chanRequestsIn (chanLife t c pc b) c)).length

/-- RFC 4254 §6.5: "Only one of these requests can succeed per channel"
(shell, exec, subsystem). -/
def isProgramReq : ChanReq → Bool
  | .shell | .exec _ | .subsystem _ => true
  | _ => false

def AtMostOneProgram (received sent : List Msg) : Prop :=
  (((wantReplyChanReqs received).zip (chanReplies sent)).filter (fun (q, m) =>
    isProgramReq q && match m with | .channelSuccess _ => true | _ => false)).length ≤ 1

/-- RFC 4254 §6.2: "Zero dimension parameters MUST be ignored. The
character/row dimensions override the pixel dimensions (when nonzero)." The
effective terminal size in characters, if given. -/
def effectiveCharSize (cols rows : UInt32) : Option Nat × Option Nat :=
  (if cols = 0 then none else some cols.toNat, if rows = 0 then none else some rows.toNat)

/-- RFC 4254 §5.2: "MUST NOT advertise a maximum packet size that would result
in transport packets larger than its transport layer is willing to receive",
and "MUST NOT generate data packets larger than its transport layer is willing
to send". A CHANNEL_DATA packet carries 9 bytes before the data (number,
recipient, length); `overhead` is the transport's per-packet framing (length
fields, minimum padding, MAC) plus that. -/
def MaxPacketAdvertOk (overhead recvLimit maxPacket : Nat) : Prop := maxPacket + overhead ≤ recvLimit

end Ssh
