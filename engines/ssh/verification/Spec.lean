module
public import Mathlib.Tactic
@[expose] public section

namespace SshSpec

/- This is the SSH server specification, independent of the implementation.
   RFC 4253 sections 4, 6, 7, 8, 9, 10, 11 and RFC 4254 sections 4, 5, 6, 7
   define the obligations below; RFC 4251 section 5 gives the string,
   uint32, boolean, name-list and mpint encodings every message uses, and
   section 6 the name syntax. RFC 4252 sections 4, 5 and 8 supply the
   password service boundary, its timeout and its attempt limit. The byte
   layout of every message the server sends (`Encodes`) and of every
   message it reads (`Decodes`) is stated here; numbers it does not
   implement decode as unrecognized and are answered with UNIMPLEMENTED
   (RFC 4253 section 11.4), except that a number of 80 or more before
   authentication is complete ends the connection (RFC 4252 section 6). RFC 4254 sections 6.3 (X11 forwarding), 6.7 and 6.9
   (window-change and signal notices from the client), 6.10 (exit
   notifications this server sends), and 7 (TCP/IP forwarding) are
   specified below.

   The machine has two layers. `Step` takes decoded inputs. `Next` is the
   machine the engine implements: it takes the peer's identification line,
   the peer's binary packets as received, and local commands, and emits
   identification lines and framed binary packets. Every received packet
   has a transition (`receive_total`); the connection may end on a packet
   only when that packet fails integrity, framing, decoding, has no
   protocol step in the current state, or its step is an error answer the
   RFC permits, such as data past the window (`refuse_only_bad`).

   Liveness is stated with fairness of the engine's own steps (weak for one
   channel, strong for the connection, since a re-exchange can interrupt a
   step) and with separate, named duties of the peer and the application:
   the peer answers CLOSE (`CloseFair`) and finishes key exchanges it starts
   (`PeerFinishesExchange`), the application grants read credit
   (`ReadSupply`), and the clock passes deadlines (`Clock`). Under these,
   every channel request, global request and direct-tcpip open is answered
   or the connection closes (`pending_answered`), every password request
   is answered or the connection closes (`password_answered`), and no
   reply is ever dropped (`reply_never_dropped`, `answer_sent`,
   `password_reply_sent`). Queued data is sent (`queued_prefix_progress`),
   received data is delivered (`received_prefix_progress`), delivered data
   reopens the window with WINDOW_ADJUST (`window_reopened`), an exit
   notice is followed by CLOSE (`exit_then_close`), and opens are confirmed
   (`open_progress`).

   The transport negotiates one suite: curve25519-sha256 key exchange
   (RFC 8731, exchange hash of RFC 5656 section 4), ssh-ed25519 host keys
   (RFC 8709), aes128-gcm@openssh.com (framing of RFC 5647 section 7), and
   hmac-sha2-256 (RFC 6668) as the named MAC.

   Where the RFC says SHOULD, this specification requires the behavior
   (for example the SERVICE_NOT_AVAILABLE disconnect of RFC 4253 section 10
   and the KEY_EXCHANGE_FAILED reason of RFC 8731 section 3). Where the RFC
   leaves a choice, the specification leaves it: padding lengths, the
   KEXINIT cookie, the ephemeral X25519 scalar, and whether a failing
   connection sends DISCONNECT before it closes. Rules that are this
   engine's choices, not RFC rules, are labeled "Engine policy".

   Parameters, not proved facts (`Config`): SHA-256, X25519, Ed25519
   signing, AES-GCM sealing, and the parsing of the identification line.
   The encoder and decoder are parameters bound by the layouts above
   (`Config.encodes`, `Config.decodeSound`, `Config.decodeComplete`). The
   exchange hash input, the KEXINIT bytes in it, the mpint encoding of K,
   and the key derivation are defined here.

   Left out, with reasons:
   - SSH versions before 2.0 (RFC 4253 section 5): the engine speaks 2.0 only.
   - Every other algorithm, among them those RFC 4253 lists as REQUIRED
     (3des-cbc in section 6.3, hmac-sha1 in section 6.4, ssh-dss in
     section 6.6, diffie-hellman-group1/14-sha1 in sections 8.1 and 8.2) and
     diffie-hellman-group14-sha256, which RFC 9142 section 4 makes a MUST:
     the engine offers one modern suite, which every current OpenSSH client
     accepts. arcfour is forbidden by RFC 8758. Compression other than
     "none" is not offered.
   - Integrity keys E and F of RFC 4253 section 7.2: the AEAD cipher uses none.
   - Server-initiated re-exchange (RFC 4253 section 9 lets either side
     start one, and RECOMMENDS new keys "after each gigabyte of
     transmitted data or after each hour of connection time"): this engine
     never sends the first KEXINIT. A KEXINIT from this side would cross
     higher layer packets the client sends before it reads ours, and this
     machine stops the connection service only from the client's KEXINIT
     to the NEWKEYS. The recommended re-exchange is therefore left to the
     client. The OpenSSH client's default RekeyLimit rekeys after an amount
     of data that depends on the cipher and sets no time limit, so a long,
     quiet connection keeps its keys past the hour.
   - Randomness of the cookie, padding bytes, and ephemeral scalar: a
     specification of outputs cannot state randomness.
   - Sending xon-xoff (RFC 4254 section 6.8, a MAY) and the client-side
     messages of section 6.10 (a server does not receive exit notices;
     they are refused like any unsupported request).
   - Terminal-mode interpretation (RFC 4254 section 8) and command
     execution: application policy; the engine passes them on unchanged.
   - Authentication methods other than "password" (RFC 4252 section 7
     makes publickey REQUIRED; hostbased in section 9) and
     SSH_MSG_USERAUTH_BANNER (section 5.4, a MAY): the engine authenticates
     by password only. A "none", publickey or other request is answered
     with USERAUTH_FAILURE listing "password", and a stock client then
     falls back to password.
   - SSH_MSG_USERAUTH_PASSWD_CHANGEREQ and password change (RFC 4252
     section 8: "if the password has expired, the server SHOULD indicate
     this by responding with SSH_MSG_USERAUTH_PASSWD_CHANGEREQ"): whether a
     password is valid is the application's decision, which is accept or
     refuse; the engine keeps no password state and so never learns that
     one has expired. It never sends CHANGEREQ. An application that has an
     expired password refuses it, which keeps "the server MUST NOT allow an
     expired password to be used for authentication". A change request
     (boolean TRUE) is answered with USERAUTH_FAILURE without partial
     success, which section 8 defines as "password changing was not
     supported". -/

/- RFC 4253 sections 6.4 and 7.1; RFC 4254 section 5.2. -/
def modulus : Nat := 2 ^ 32

/- RFC 4253 section 6.4: packet sequences wrap, including ignored packets;
   rekey never resets them. These are not channel byte acknowledgements. -/
def advance (sequence : Nat) : Nat := (sequence + 1) % modulus

/- RFC 4253 section 6.4. -/
theorem advance_bounded (sequence : Nat) : advance sequence < modulus := by
  exact Nat.mod_lt _ (by norm_num [modulus])

/- RFC 4251 section 5: uint32, four bytes, most significant first. -/
def be32 (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n / 2 ^ 24 % 256), UInt8.ofNat (n / 2 ^ 16 % 256),
    UInt8.ofNat (n / 2 ^ 8 % 256), UInt8.ofNat (n % 256)]

/- RFC 4251 section 5: a string is its uint32 length followed by its bytes. -/
def sshString (bytes : List UInt8) : List UInt8 := be32 bytes.length ++ bytes

/- RFC 4251 section 5: the mpint of a non-negative integer given as
   big-endian bytes. Leading zero bytes are dropped ("Unnecessary leading
   bytes with the value 0 or 255 MUST NOT be included"), a zero byte is
   put back when the top bit is set ("the number MUST be preceded by a zero
   byte"), and zero is the empty string ("stored as a string with zero
   bytes of data"). RFC 8731 section 3.1 reads the X25519 output as such an
   unsigned big-endian integer. -/
def mpintUnsigned (bigEndian : List UInt8) : List UInt8 :=
  let digits := bigEndian.dropWhile (· == 0)
  sshString (if digits.head?.any (128 ≤ ·) then 0 :: digits else digits)

/- RFC 4251 section 5: the encoding of zero has no data bytes. -/
theorem mpint_zero (n : Nat) : mpintUnsigned (List.replicate n 0) = be32 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [mpintUnsigned, sshString] at ih ⊢
    simp [List.replicate_succ]

/- RFC 4253 section 4.2. The peer may omit CR for compatibility (section 5);
   this server always sends it. -/
structure Identification where
  protocol : String
  software : List Nat
  comments : Option (List Nat)
  carriageReturn : Bool
  deriving DecidableEq

/- RFC 4253 section 4.2: "SSH-protoversion-softwareversion SP comments CR
   LF"; protoversion "2.0"; softwareversion printable US-ASCII without
   whitespace or minus; comments without the line terminators; "The null
   character MUST NOT be sent"; at most 255 characters with CR and LF. -/
def Identification.Valid (v : Identification) : Prop :=
  v.protocol = "2.0" ∧ v.software ≠ [] ∧
  (∀ b ∈ v.software, 33 ≤ b ∧ b ≤ 126 ∧ b ≠ 45) ∧
  (∀ text ∈ v.comments, ∀ b ∈ text, b ≠ 0 ∧ b ≠ 10 ∧ b ≠ 13 ∧ b < 256) ∧
  8 + v.software.length + (v.comments.map (fun s => s.length + 1)).getD 0 +
    (if v.carriageReturn then 2 else 1) ≤ 255

/- RFC 4253 section 4.2: "The identification MUST be terminated by a single
   Carriage Return (CR) and a single Line Feed (LF) character". What this
   server may send. -/
def Identification.Sendable (v : Identification) : Prop :=
  v.Valid ∧ v.carriageReturn = true

/- RFC 4253 sections 4.2 and 8: the line without CR LF, as it enters the
   exchange hash. -/
def Identification.line (v : Identification) : List UInt8 :=
  ("SSH-".toList ++ v.protocol.toList ++ ['-']).map (fun c => UInt8.ofNat c.toNat) ++
    v.software.map UInt8.ofNat ++
    (match v.comments with
     | some text => 32 :: text.map UInt8.ofNat
     | none => [])

/- RFC 4253 section 4.2: the bytes this server puts on the wire. -/
def Identification.wire (v : Identification) : List UInt8 := v.line ++ [13, 10]

/- RFC 4253 section 4.2: the wire line ends in a single CR and a single LF. -/
theorem line_terminated (v : Identification) :
    v.wire.getLast? = some 10 ∧ v.wire.dropLast.getLast? = some 13 := by
  simp [Identification.wire, List.dropLast_append_of_ne_nil]

/- RFC 4253 section 6: one binary packet after decryption and integrity
   checking. The packet_length and padding_length fields are implied by the
   lists; "mac" is checked by the cipher. -/
structure Frame where
  payload : List UInt8
  padding : List UInt8
  deriving DecidableEq

/- RFC 4253 section 6 for the cleartext epoch: padding of 4 to 255 bytes,
   "the total length of (packet_length || padding_length || payload ||
   random padding) is a multiple of the cipher block size or 8, whichever is
   larger", and at least 16 bytes. RFC 5647 section 7.2 for AES-GCM: the
   length field is not encrypted and not counted, and the 16-byte AES
   block is the alignment. -/
def Frame.Aligned (f : Frame) (aead : Bool) : Prop :=
  4 ≤ f.padding.length ∧ f.padding.length ≤ 255 ∧
  16 ≤ 5 + f.payload.length + f.padding.length ∧
  (if aead then (1 + f.payload.length + f.padding.length) % 16 = 0
   else (5 + f.payload.length + f.padding.length) % 8 = 0)

/- RFC 4253 section 6.1: "All implementations MUST be able to process
   packets with an uncompressed payload length of 32768 bytes or less and a
   total packet size of 35000 bytes or less (including 'packet_length',
   'padding_length', 'payload', 'random padding', and 'mac')." Section 6.4:
   with no MAC in effect "its length MUST be zero"; the AES-GCM tag is 16
   bytes (RFC 5647 section 7.3). -/
def Frame.Within (f : Frame) (aead : Bool) : Prop :=
  f.payload.length ≤ 32768 ∧
  5 + f.payload.length + f.padding.length + (if aead then 16 else 0) ≤ 35000

/- RFC 4253 section 6 for the cleartext epoch: the received bytes are
   uint32 packet_length, byte padding_length, payload, padding, and an empty
   MAC (section 6.4). -/
def clearFrame (wire : List UInt8) : Option Frame :=
  match wire with
  | a :: b :: c :: d :: p :: rest =>
    let length := a.toNat * 2 ^ 24 + b.toNat * 2 ^ 16 + c.toNat * 2 ^ 8 + d.toNat
    if length = rest.length + 1 ∧ p.toNat ≤ rest.length then
      some ⟨rest.take (rest.length - p.toNat), rest.drop (rest.length - p.toNat)⟩
    else none
  | _ => none

/- RFC 4253 section 7.1. The server implements a singleton offer in each
   category; all eight categories must intersect the client's ordered lists. -/
structure Offer where
  kex : List String
  host : List String
  cipherCS : List String
  cipherSC : List String
  macCS : List String
  macSC : List String
  compressionCS : List String
  compressionSC : List String
  follows : Bool
  deriving DecidableEq

/- RFC 4253 section 7.1. These names describe the engine's supported subset;
   their cryptographic algorithms are specified in other documents. Section
   7.1 requires a common name in each category, MAC included. -/
def Offer.Agreed (o : Offer) : Prop :=
  "curve25519-sha256" ∈ o.kex ∧ "ssh-ed25519" ∈ o.host ∧
  "aes128-gcm@openssh.com" ∈ o.cipherCS ∧
  "aes128-gcm@openssh.com" ∈ o.cipherSC ∧
  "hmac-sha2-256" ∈ o.macCS ∧ "hmac-sha2-256" ∈ o.macSC ∧
  "none" ∈ o.compressionCS ∧ "none" ∈ o.compressionSC

/- RFC 4253 section 7.1: the server's name-lists. The languages lists are
   empty, which the encoding writes; first_kex_packet_follows is FALSE
   because the server never sends a guessed packet. -/
def serverOffer : Offer :=
  ⟨["curve25519-sha256"], ["ssh-ed25519"], ["aes128-gcm@openssh.com"],
    ["aes128-gcm@openssh.com"], ["hmac-sha2-256"], ["hmac-sha2-256"], ["none"], ["none"],
    false⟩

/- RFC 4253 section 7.1: a KEXINIT this server sends. Its bytes, with the
   reserved uint32 0, are `serverKexInitBytes`. -/
structure KexInit where
  cookie : List UInt8
  offer : Offer
  deriving DecidableEq

/- RFC 4253 section 7.1: "The 'cookie' MUST be a random value generated by
   the sender": 16 bytes; which bytes is the sender's choice. -/
def KexInit.Ours (k : KexInit) : Prop := k.cookie.length = 16 ∧ k.offer = serverOffer

/- RFC 4253 sections 7 and 7.1. Only the next packet is discarded when a
   guessed key exchange or host algorithm is wrong. -/
def Offer.WrongGuess (o : Offer) : Bool :=
  o.follows && !(o.kex.head? == some "curve25519-sha256" &&
    o.host.head? == some "ssh-ed25519")

/- RFC 4253 section 7.1. With one supported algorithm, membership implies
   the required first common choice, regardless of preceding client names. -/
theorem singleton_choice (client : List String) (name : String)
    (h : name ∈ client) : client.find? (fun x => x == name) = some name := by
  induction client with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    by_cases hx : x = name
    · subst x; simp
    · simp [hx, ih (h.resolve_left (Ne.symm hx))]

/- RFC 4253 section 7.1: because the server's offer has exactly one name in
   each list, the algorithm chosen in each category is that name. -/
theorem server_offer_singletons :
    serverOffer.kex = ["curve25519-sha256"] ∧ serverOffer.host = ["ssh-ed25519"] ∧
      serverOffer.follows = false := ⟨rfl, rfl, rfl⟩

/- RFC 4253 section 7.2: the first exchange hash is the immutable session
   identifier. Values here are byte strings supplied by the negotiated hash. -/
def sessionAfter (session : Option (List UInt8)) (hash : List UInt8) :
    Option (List UInt8) := some (session.getD hash)

/- RFC 4253 sections 7.2 and 9. -/
theorem session_preserved (session hash : List UInt8) :
    sessionAfter (some session) hash = some session := by rfl

/- RFC 4253 section 7.2: K1 = HASH(K || H || X || session_id), then
   "K2 = HASH(K || H || K1), K3 = HASH(K || H || K1 || K2)" and so on; "the
   key is taken from the beginning of this value". Each round appends one
   digest, so `length` rounds are always enough. -/
def keyExtend (hash : List UInt8 → List UInt8) (kh : List UInt8) :
    Nat → List UInt8 → List UInt8
  | 0, key => key
  | rounds + 1, key => keyExtend hash kh rounds (key ++ hash (kh ++ key))

def keyMaterial (hash : List UInt8 → List UInt8) (encodedK h session : List UInt8)
    (label : UInt8) (length : Nat) : List UInt8 :=
  (keyExtend hash (encodedK ++ h) length (hash (encodedK ++ h ++ [label] ++ session))).take length

/- RFC 4253 section 7.2: "Key data MUST be taken from the beginning of the
   hash output": a key that fits one digest is its prefix. -/
theorem keyMaterial_short (hash : List UInt8 → List UInt8) (k h session : List UInt8)
    (label : UInt8) (length : Nat) (hl : length ≤ (hash (k ++ h ++ [label] ++ session)).length) :
    keyMaterial hash k h session label length =
      (hash (k ++ h ++ [label] ++ session)).take length := by
  unfold keyMaterial
  suffices ∀ rounds key, key.length ≥ length →
      (keyExtend hash (k ++ h) rounds key).take length = key.take length from
    this length _ hl
  intro rounds
  induction rounds with
  | zero => intro key _; rfl
  | succ r ih =>
    intro key hk
    simp only [keyExtend]
    rw [ih _ (by simp; omega), List.take_append_of_le_length hk]

/- RFC 4253 section 7.2: one direction's initial IV and encryption key. -/
structure Keys where
  iv : List UInt8
  key : List UInt8
  deriving DecidableEq

/- RFC 4253 section 7.2: "A" and "C" are client to server (what this server
   receives), "B" and "D" server to client. AES-128-GCM uses a 12-byte IV
   and a 16-byte key (RFC 5647 section 7.1). -/
structure KeySet where
  receive : Keys
  send : Keys
  deriving DecidableEq

/- RFC 4253 section 7.2: "The same hash algorithm MUST be used in key
   derivation"; K is encoded as mpint and session_id as raw data. -/
def deriveKeys (hash : List UInt8 → List UInt8) (k h session : List UInt8) : KeySet :=
  ⟨⟨keyMaterial hash k h session 65 12, keyMaterial hash k h session 67 16⟩,
    ⟨keyMaterial hash k h session 66 12, keyMaterial hash k h session 68 16⟩⟩

/- RFC 7748 section 4.1: the X25519 base point u = 9, little-endian. -/
def basepoint : List UInt8 := 9 :: List.replicate 31 0

/- RFC 4253 sections 4.2, 7, 7.3, 9, 10; RFC 4252 section 5. These names
   are the engine's transport states; NEWKEYS is tracked in both directions. -/
inductive Phase where
  | version | algorithms | exchange | newKeys | service | authentication | connection | closed
  deriving DecidableEq

/- RFC 4253 section 9: a rekey resumes the same higher service. -/
def Phase.Established (p : Phase) : Prop :=
  p = .service ∨ p = .authentication ∨ p = .connection

/- RFC 4253 section 11.1: the disconnection reason codes. -/
inductive Reason where
  | hostNotAllowedToConnect | protocolError | keyExchangeFailed | reserved | macError
  | compressionError | serviceNotAvailable | protocolVersionNotSupported
  | hostKeyNotVerifiable | connectionLost | byApplication | tooManyConnections
  | authCancelledByUser | noMoreAuthMethodsAvailable | illegalUserName
  deriving DecidableEq

/- RFC 4253 section 11.1: the uint32 each reason is sent as. -/
def Reason.code : Reason → Nat
  | .hostNotAllowedToConnect => 1 | .protocolError => 2 | .keyExchangeFailed => 3
  | .reserved => 4 | .macError => 5 | .compressionError => 6 | .serviceNotAvailable => 7
  | .protocolVersionNotSupported => 8 | .hostKeyNotVerifiable => 9 | .connectionLost => 10
  | .byApplication => 11 | .tooManyConnections => 12 | .authCancelledByUser => 13
  | .noMoreAuthMethodsAvailable => 14 | .illegalUserName => 15

/- RFC 4253 section 11.1: distinct reasons have distinct codes. -/
theorem reason_code_injective (a b : Reason) (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> first | rfl | simp [Reason.code] at h

/- RFC 4253 sections 4.2, 7, 7.3, 10, 11; RFC 5656 section 4 as RFC 8731
   uses it. Each received message with the fields this machine reads. The
   version carries its line without CR LF and KEXINIT its payload, since
   both enter the exchange hash verbatim (RFC 4253 section 8). -/
inductive Message where
  | version (identification : Identification) (line : List UInt8)
  | algorithms (offer : Offer) (payload : List UInt8)
  | exchange (clientKey : List UInt8)
  | newKeys
  | service (name : String)
  | ignore | debug | unimplemented
  | unknown | disconnect
  /- RFC 4252 section 6: a user authentication message (numbers 51 to 79)
     other than USERAUTH_REQUEST; the server sends those, it reads none. -/
  | authOther
  /- RFC 4252 section 6: a number of 80 or more that this server does not
     read. Those numbers are "reserved for protocols running after this
     authentication protocol". -/
  | lateUnknown

/- RFC 4254 sections 4 and 7.1. A global request binds or cancels a TCP/IP
   forwarding listener; other names are refused when a reply is wanted. -/
inductive Global where
  | tcpipForward (address : List UInt8) (port : Nat)
  | cancelForward (address : List UInt8) (port : Nat)
  | other
  deriving DecidableEq

/- RFC 4254 sections 5.1, 6.1, 6.3.2 and 7.2: channel types with their open data.
   Originator addresses and ports are the peer's report, not checked. -/
inductive OpenKind where
  | session
  | direct (host : List UInt8) (port : Nat) (originator : List UInt8) (originatorPort : Nat)
  | forwarded (address : List UInt8) (port : Nat) (originator : List UInt8)
      (originatorPort : Nat)
  | x11 (originator : List UInt8) (originatorPort : Nat)
  | other
  deriving DecidableEq

/- RFC 4254 section 6.10: how the program at a channel ended. -/
inductive Exit where
  | status (status : Nat)
  | signal (name : String) (coreDumped : Bool) (message language : List UInt8)
  deriving DecidableEq

/- RFC 4254 section 6.10: the signal names, without the "SIG" prefix. -/
def signalNames : List String :=
  ["ABRT", "ALRM", "FPE", "HUP", "ILL", "INT", "KILL", "PIPE", "QUIT", "SEGV", "TERM",
    "USR1", "USR2"]

/- RFC 4251 section 6 and RFC 4254 section 6.10: a listed signal name, or a
   local name@domain extension with one at-sign and a domain. Every name is
   printable US-ASCII without commas, at most 64 characters. -/
def SignalName (name : String) : Prop :=
  name.length ≤ 64 ∧ (∀ c ∈ name.toList, 0x21 ≤ c.toNat ∧ c.toNat ≤ 0x7e ∧ c ≠ ',') ∧
  (name ∈ signalNames ∨ ∃ pre domain : List Char,
    name.toList = pre ++ '@' :: domain ∧ '@' ∉ pre ∧ '@' ∉ domain ∧ domain ≠ [] ∧ pre ≠ [])

def isAlpha (b : UInt8) : Bool := (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)

def isDigit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

/- RFC 3066 section 2.1, as RFC 4254 section 6.10 uses it: empty, or a
   primary subtag of 1 to 8 letters followed by subtags of 1 to 8 letters
   or digits, each after a hyphen. -/
def LanguageTag (tag : List UInt8) : Prop :=
  tag = [] ∨ ∃ (primary : List UInt8) (subtags : List (List UInt8)),
    tag = primary ++ (subtags.map (fun t => 45 :: t)).flatten ∧
    primary ≠ [] ∧ primary.length ≤ 8 ∧ primary.all isAlpha ∧
    ∀ t ∈ subtags, t ≠ [] ∧ t.length ≤ 8 ∧ t.all (fun b => isAlpha b || isDigit b)

/- RFC 3629: the bytes are UTF-8. -/
def Utf8 (bytes : List UInt8) : Prop := (String.fromUTF8? (ByteArray.mk bytes.toArray)).isSome

/- RFC 4254 section 6.10: what an exit notice may carry. The status is a
   uint32; a signal has a valid name, a UTF-8 message, and a language tag. -/
def Exit.Valid : Exit → Prop
  | .status code => code < modulus
  | .signal name _ message language => SignalName name ∧ Utf8 message ∧ LanguageTag language

/- RFC 4253 sections 4.2, 7.1, 7.3, 10, 11.4; RFC 4254 sections 4 and 5.
   Channel recipients are peer numbers on output, local numbers on input.
   Pending names are local observations, never identifiers added to the wire. -/
inductive Output where
  | identification (line : Identification)
  | algorithms (kexInit : KexInit)
  | exchangeReply (hostKey serverKey signature : List UInt8)
  | newKeys | serviceAccept (name : String)
  | authentication (accepted : Bool)
  | unimplemented (sequence : Nat)
  | disconnect (reason : Reason)
  | openConfirmation (peer localId window packet : Nat)
  | openFailure (peer reason : Nat)
  | channelOpen (localId window packet : Nat) (kind : OpenKind)
  | exit (peer : Nat) (exit : Exit)
  | globalReply (accepted : Bool) (bound : Option Nat)
  | data (peer bytes : Nat)
  /- RFC 4254 sections 5.2 and 6.6: data of another type, such as
     SSH_EXTENDED_DATA_STDERR (1). -/
  | extendedData (peer code bytes : Nat)
  | windowAdjust (peer bytes : Nat)
  | eof (peer : Nat)
  | close (peer : Nat)
  | requestReply (peer : Nat) (accepted : Bool)
  deriving DecidableEq

/- RFC 4254 section 6.2: "Zero dimension parameters MUST be ignored. The
   character/row dimensions override the pixel dimensions (when nonzero)."
   One axis of a terminal size, in the unit that applies; the decoder
   builds it from the character and pixel fields with `Axis.of`, so
   characters and pixels are never mixed up. -/
inductive Axis where
  | characters (count : Nat)
  | pixels (count : Nat)
  | unspecified
  deriving DecidableEq

def Axis.of (characters pixels : Nat) : Axis :=
  if characters ≠ 0 then .characters characters
  else if pixels ≠ 0 then .pixels pixels else .unspecified

/- RFC 4254 section 6.2: zero fields are ignored. -/
theorem axis_zero_ignored : Axis.of 0 0 = .unspecified := by simp [Axis.of]

/- RFC 4254 section 6.2: nonzero characters override pixels. -/
theorem axis_characters_override (c p : Nat) (h : c ≠ 0) : Axis.of c p = .characters c := by
  simp [Axis.of, h]

/- RFC 4254 section 6.2: pixels count only when characters are zero. -/
theorem axis_pixels (p : Nat) (h : p ≠ 0) : Axis.of 0 p = .pixels p := by
  simp [Axis.of, h]

/- RFC 4254 sections 5.4, 6.2, 6.3.1, 6.4, 6.5, 6.7 and 6.9: the channel
   requests a client sends to a server. Payloads are delivered unchanged to
   application policy; that policy owns terminal allocation, environment
   filtering and execution authorization. Requests the server does not
   support, including the server-to-client messages of sections 6.8 and
   6.10 if a client sends them, decode as `unsupported`. -/
inductive Request where
  | pty (terminal : String) (width height : Axis) (modes : List UInt8)
  | x11 (single : Bool) (protocol cookie : List UInt8) (screen : Nat)
  | env (name value : List UInt8)
  | shell
  | exec (command : List UInt8)
  | subsystem (name : String)
  | windowChange (width height : Axis)
  | signal (name : String)
  | unsupported
  deriving DecidableEq

/- RFC 4254 sections 6.7 and 6.9: window-change and signal are sent with
   want reply FALSE; they take no decision and get no reply. -/
def Request.notice : Request → Bool
  | .windowChange .. | .signal _ => true
  | _ => false

/- RFC 4254 section 6.5: only one program-start request may succeed. -/
def Request.starts : Request → Bool
  | .shell | .exec _ | .subsystem _ => true
  | _ => false

/- RFC 4254 sections 5 and 6; RFC 4252 section 8. Delivery observations
   describe the engine boundary, not additional SSH wire messages. -/
inductive Delivery where
  | password (pending : Nat)
  | opened (localId : Nat)
  | writable (localId more : Nat)
  | data (localId bytes : Nat) (extended : Option Nat)
  | request (pending localId : Nat) (request : Request)
  | notice (localId : Nat) (request : Request)
  | «open» (pending localId : Nat) (kind : OpenKind)
  | global (pending : Nat) (request : Global)
  | globalRefused (pending : Nat)
  | confirmed (token localId : Nat)
  | refused (token reason : Nat)
  | eof (localId : Nat)
  | closed (localId : Nat)
  | disconnected
  | timedOut
  | failed (reason : Reason)
  deriving DecidableEq

/- RFC 4253 sections 4.2, 6.4, 7.2, 7.3 and 8. Epochs distinguish old and
   new keys; every emitted packet is stamped with its outgoing epoch, keys
   and sequence. The two lines and two KEXINIT payloads are kept for the
   exchange hash. `next` holds the keys of the latest exchange until each
   direction takes them into use. -/
structure Transport where
  phase : Phase
  resume : Phase
  session : Option (List UInt8)
  epoch : Nat
  incoming : Nat
  outgoing : Nat
  receivedNewKeys : Bool
  sentNewKeys : Bool
  discardGuess : Bool
  receiveSequence : Nat
  sendSequence : Nat
  sentIdentification : Bool := false
  clientLine : List UInt8 := []
  serverLine : List UInt8 := []
  clientKexInit : List UInt8 := []
  serverKexInit : Option KexInit := none
  next : Option KeySet := none
  incomingKeys : Option Keys := none
  outgoingKeys : Option Keys := none

/- RFC 4253 sections 4.2, 6.2, 6.4 and 7.3: epoch zero denotes cleartext,
   compression and integrity initially none; both packet sequences start zero. -/
def initialTransport : Transport :=
  { phase := .version, resume := .service, session := none, epoch := 0, incoming := 0,
    outgoing := 0, receivedNewKeys := false, sentNewKeys := false, discardGuess := false,
    receiveSequence := 0, sendSequence := 0 }

/- RFC 4253 sections 6.4 and 7.3. -/
structure Emission where
  message : Output
  epoch : Nat
  keys : Option Keys
  sequence : Option Nat

/- RFC 4253 section 4.2: the identification line is not a binary packet. -/
def Output.line : Output → Bool
  | .identification _ => true
  | _ => false

/- RFC 4253 sections 6.4 and 7.3: a packet goes out under the current
   outgoing keys with the next sequence number. -/
def emit (t : Transport) (o : Output) : Emission :=
  ⟨o, t.outgoing, t.outgoingKeys, if o.line then none else some t.sendSequence⟩

/- RFC 4253 section 6.4: each binary packet gets a successive sequence,
   including when one step sends several packets. -/
def emissions (t : Transport) (outputs : List Output) : List Emission :=
  outputs.mapIdx (fun i o => emit { t with sendSequence := (t.sendSequence + i) % modulus } o)

/- RFC 4253 sections 7.3 and 9. Each direction switches independently. -/
def resumeAfterKeys (t : Transport) : Phase :=
  if t.sentNewKeys && t.receivedNewKeys then t.resume else .newKeys

/- RFC 4254 section 6.3.1: X11 forwarding a session allows, for one
   connection or for many. -/
inductive X11Grant where
  | off | single | many
  deriving DecidableEq

/- RFC 4254 section 6.3.1: an accepted x11-req grants forwarding; any other
   answer leaves the grant as it was. -/
def grantAfter : Request → Bool → X11Grant → X11Grant
  | .x11 single _ _ _, true, _ => if single then .single else .many
  | _, _, g => g

/- RFC 4254 sections 5.1 and 5.3: a number remains allocated until BOTH
   CLOSE messages have been exchanged. EOF is independent in each direction.
   X11 is the session's forwarding grant (section 6.3.1). Session marks a
   session channel, the only kind section 6 gives requests, X11 grants,
   and exit notices; direct-tcpip, forwarded-tcpip and x11 channels are not. -/
structure Channel where
  localId : Nat
  peer : Nat
  send : Nat
  receive : Nat
  packet : Nat
  receivePacket : Nat
  credit : Nat := 0
  queued : Nat := 0
  /- The queued bytes as segments, each tagged with its extended-data type
     (none for ordinary data), in the order they leave (RFC 4254 section
     5.2). They add up to `queued` (`Channel.Sound`). -/
  outgoing : List (Option Nat × Nat) := []
  buffered : List (Option Nat × Nat) := []
  adjust : Nat := 0
  readCredit : Nat := 0
  confirmed : Bool := false
  sentEof : Bool := false
  receivedEof : Bool := false
  eofDelivered : Bool := false
  sentClose : Bool := false
  receivedClose : Bool := false
  reset : Bool := false
  started : Bool := false
  x11 : X11Grant := .off
  exit : Option Exit := none
  exited : Bool := false
  session : Bool := false
  closeOwed : Bool := false
  emitted : Nat := 0
  received : Nat := 0
  delivered : Nat := 0

/- RFC 4254 sections 5.2 and 6.6. Segments retain extended-data tags;
   ordinary and extended data share exactly one receive window. -/
def bufferedBytes (c : Channel) : Nat := (c.buffered.map Prod.snd).sum

/- RFC 4254 sections 5.1 and 5.2. The 4096 capacities are engine storage
   choices, not RFC limits. Send includes unreserved peer window space.
   Section 5.1 sets no minimum for the peer's maximum packet size, so zero
   is allowed (no data can then be sent to that peer). Section 5.2: "The
   connection layer MUST NOT advertise a maximum packet size that would
   result in transport packets larger than its transport layer is willing
   to receive": 32755 data bytes plus the 13 bytes of an EXTENDED_DATA
   header fill the 32768-byte payload of RFC 4253 section 6.1. -/
def Channel.Valid (c : Channel) : Prop :=
  c.localId < modulus ∧ c.peer < modulus ∧
  c.send + c.queued < modulus ∧ c.receive < modulus ∧
  c.packet < modulus ∧ 0 < c.receivePacket ∧ c.receivePacket ≤ 32755 ∧
  c.credit ≤ c.send ∧ c.queued + c.credit ≤ 4096 ∧
  c.receive + bufferedBytes c + c.adjust ≤ 4096

/- RFC 4254 section 5.3: "The channel is considered closed for a party when
   it has both sent and received SSH_MSG_CHANNEL_CLOSE". Reset here is the
   application's abort, implemented by CLOSE, not an invented SSH RESET
   packet. -/
def Channel.Terminal (c : Channel) : Prop := c.sentClose = true ∧ c.receivedClose = true

/- RFC 4254 sections 5.2, 5.3 and 6.6: local commands and received packets
   are distinct. Emission is an observable step, not a reservation. -/
inductive ChannelMessage where
  | confirm
  | adjust (bytes : Nat)
  | data (bytes : Nat) (extended : Option Nat)
  | send (bytes : Nat) (extended : Option Nat)
  | emit (bytes : Nat)
  | writable (more : Nat)
  | read (more : Nat)
  | delivered (bytes : Nat)
  | deliverEof
  | consumed (bytes : Nat)
  | eof | sendEof | sendClose | close | reset
  | exit (exit : Exit) | sendExit
  deriving DecidableEq

/- RFC 4254 sections 5.2 and 6.6: a segment of the given type goes out as
   SSH_MSG_CHANNEL_DATA (none) or SSH_MSG_CHANNEL_EXTENDED_DATA (some code). -/
def chunk (peer : Nat) : Option Nat → Nat → Output
  | none, bytes => .data peer bytes
  | some code, bytes => .extendedData peer code bytes

/- RFC 4254 sections 5.2 and 6.6: the payload bytes before the data:
   message number, recipient channel, string length (9), and the
   data_type_code for extended data (13). -/
def chunkHeader : Option Nat → Nat
  | none => 9
  | some _ => 13

/- RFC 4254 sections 5.1, 5.2, 5.3, 6.6 and 6.10. List segments are
   already decoded data. Preconditions are the safety rules, not
   implementation error recovery. -/
inductive ChannelStep : Channel → ChannelMessage → Channel → List Output → List Delivery → Prop where
  | confirm (c) (h : c.confirmed = false) (hc : c.sentClose = false) :
      ChannelStep c .confirm { c with confirmed := true }
        [.openConfirmation c.peer c.localId c.receive c.receivePacket] [.opened c.localId]
  | adjust (c bytes) (hc : c.sentClose = false) (h : c.send + c.queued + bytes < modulus) :
      ChannelStep c (.adjust bytes) { c with send := c.send + bytes } [] []
  /- RFC 4254 section 5.3: after our CLOSE and before the peer's, the peer
     may still send WINDOW_ADJUST, DATA and EXTENDED_DATA that crossed our
     CLOSE. They are legal and are dropped; window rules still hold. -/
  | adjustAfterClose (c bytes) (hc : c.sentClose = true) (hr : c.receivedClose = false)
      (h : c.send + c.queued + bytes < modulus) :
      ChannelStep c (.adjust bytes) c [] []
  | data (c bytes kind) (hc : c.sentClose = false) (he : c.receivedEof = false)
      (hw : bytes ≤ c.receive) (hp : bytes ≤ c.receivePacket)
      (hb : bufferedBytes c + bytes ≤ 4096) :
      ChannelStep c (.data bytes kind) { c with
        receive := c.receive - bytes,
        buffered := if bytes = 0 then c.buffered else c.buffered ++ [(kind, bytes)],
        received := c.received + bytes } [] []
  /- RFC 4254 section 5.2: "Both parties MAY ignore all extra data sent
     after the allowed window is empty." The bytes within the window are
     taken and the rest is dropped. Treating the excess as a protocol
     error instead is the other permitted choice (`Step.windowExceeded`). -/
  | dataExcess (c bytes kind) (hc : c.sentClose = false) (he : c.receivedEof = false)
      (hw : c.receive < bytes) (hp : bytes ≤ c.receivePacket)
      (hb : bufferedBytes c + c.receive ≤ 4096) :
      ChannelStep c (.data bytes kind) { c with
        receive := 0,
        buffered := if c.receive = 0 then c.buffered else c.buffered ++ [(kind, c.receive)],
        received := c.received + c.receive } [] []
  /- Data that crossed our CLOSE is dropped; extra data past the window
     too (section 5.2), so the window goes to zero at most. -/
  | dataAfterClose (c bytes kind) (hc : c.sentClose = true) (hr : c.receivedClose = false)
      (he : c.receivedEof = false) (hp : bytes ≤ c.receivePacket) :
      ChannelStep c (.data bytes kind) { c with receive := c.receive - bytes } [] []
  /- Engine policy: no data is taken from the application after it
     reported the program's exit (hx). RFC 4254 section 6.10 does not forbid
     it. The application names the type of the bytes it hands over: none
     for ordinary data, or a uint32 data_type_code such as
     SSH_EXTENDED_DATA_STDERR (1) for a program's stderr (sections 5.2
     and 6.6). -/
  | send (c bytes kind) (hc : c.sentClose = false) (he : c.sentEof = false)
      (hx : c.exited = false) (hw : bytes ≤ c.credit) (hs : bytes ≤ c.send) (hb : c.queued + bytes ≤ 4096)
      (hk : ∀ code ∈ kind, code < modulus) :
      ChannelStep c (.send bytes kind) { c with
        send := c.send - bytes,
        credit := c.credit - bytes,
        queued := c.queued + bytes,
        outgoing := if bytes = 0 then c.outgoing else c.outgoing ++ [(kind, bytes)] } [] []
  /- RFC 4254 sections 5.2 and 6.6: the next queued bytes leave in order,
     each packet carrying bytes of one type, as DATA or EXTENDED_DATA. -/
  | emit (c bytes kind n rest) (hconfirm : c.confirmed = true) (hc : c.receivedClose = false)
      (he : c.sentEof = false) (hclose : c.sentClose = false)
      (hr : c.reset = false) (hn : 0 < bytes) (hw : bytes ≤ c.queued)
      (hs : c.outgoing = (kind, n) :: rest) (hseg : bytes ≤ n)
      (hp : bytes ≤ c.packet) (ht : bytes + chunkHeader kind ≤ 32768) :
      ChannelStep c (.emit bytes) { c with
        queued := c.queued - bytes,
        outgoing := if bytes = n then rest else (kind, n - bytes) :: rest,
        emitted := c.emitted + bytes } [chunk c.peer kind bytes] []
  | writable (c more) (hc : c.sentClose = false) (he : c.sentEof = false)
      (hx : c.exited = false) (hn : 0 < more) (hw : c.credit + more ≤ c.send)
      (hb : c.queued + c.credit + more ≤ 4096) :
      ChannelStep c (.writable more) { c with credit := c.credit + more }
        [] [.writable c.localId more]
  | read (c more) :
      ChannelStep c (.read more) { c with readCredit := min (2 ^ 64 - 1) (c.readCredit + more) } [] []
  | delivered (c kind bytes count rest) (hb : c.buffered = (kind, bytes) :: rest)
      (hn : count ≤ bytes) (hr : count ≤ c.readCredit) :
      ChannelStep c (.delivered count) { c with
        buffered := if count = bytes then rest else (kind, bytes - count) :: rest,
        readCredit := c.readCredit - count,
        delivered := c.delivered + count,
        adjust := if c.sentClose then c.adjust else c.adjust + count }
        [] [.data c.localId count kind]
  | consumed (c bytes) (hc : c.sentClose = false) (ha : bytes ≤ c.adjust)
      (hw : c.receive + bytes < modulus) :
      ChannelStep c (.consumed bytes) { c with
        receive := c.receive + bytes,
        adjust := c.adjust - bytes } [.windowAdjust c.peer bytes] []
  | eof (c) (he : c.receivedEof = false) (hc : c.receivedClose = false) :
      ChannelStep c .eof { c with receivedEof := true } [] []
  | deliverEof (c) (he : c.receivedEof = true) (hb : c.buffered = [])
      (hd : c.eofDelivered = false) :
      ChannelStep c .deliverEof { c with eofDelivered := true } [] [.eof c.localId]
  /- Engine policy: a reported exit goes out before EOF (hx). RFC 4254
     section 6.10 orders the exit message only before CLOSE. -/
  | sendEof (c) (he : c.sentEof = false) (hc : c.sentClose = false)
      (hq : c.queued = 0) (hconfirm : c.confirmed = true) (hx : c.exit = none) :
      ChannelStep c .sendEof { c with
        sentEof := true,
        credit := 0 } [.eof c.peer] []
  /- RFC 4254 section 6.10: "The channel needs to be closed with
     SSH_MSG_CHANNEL_CLOSE after this message", so a reported exit is sent
     before CLOSE (hx). -/
  | sendClose (c) (hc : c.sentClose = false) (hq : c.queued = 0)
      (hconfirm : c.confirmed = true) (hx : c.exit = none) :
      ChannelStep c .sendClose { c with
        sentClose := true,
        credit := 0 } [.close c.peer] []
  | close (c) (hc : c.receivedClose = false) :
      ChannelStep c .close { c with
        receivedClose := true,
        sentClose := true,
        credit := 0,
        queued := 0,
        outgoing := [],
        adjust := 0,
        exit := none }
        (if c.sentClose then [] else [.close c.peer]) []
  /- RFC 4254 section 5.1: the recipient of CHANNEL_OPEN "responds with
     either SSH_MSG_CHANNEL_OPEN_CONFIRMATION or SSH_MSG_CHANNEL_OPEN_FAILURE".
     An abort before this side confirmed the peer's open is therefore an
     OPEN_FAILURE, with a reason code of the engine's choice; the channel
     never opened, so it is done at once and no CLOSE is exchanged. -/
  | resetUnconfirmed (c reason) (h : c.confirmed = false) (hc : c.sentClose = false)
      (hr : c.reset = false) (hreason : reason < modulus) :
      ChannelStep c .reset { c with
        sentClose := true,
        receivedClose := true,
        reset := true,
        credit := 0,
        queued := 0,
        outgoing := [],
        buffered := [],
        adjust := 0,
        exit := none }
        [.openFailure c.peer reason] [.closed c.localId]
  | reset (c) (hconfirm : c.confirmed = true) (hc : ¬c.Terminal) (hr : c.reset = false) :
      ChannelStep c .reset { c with
        sentClose := true,
        reset := true,
        credit := 0,
        queued := 0,
        outgoing := [],
        buffered := [],
        adjust := 0,
        exit := none }
        (if c.sentClose then [] else [.close c.peer]) [.closed c.localId]
  | exit (c e) (hs : c.session = true) (hc : c.sentClose = false) (hx : c.exited = false)
      (hv : e.Valid) :
      ChannelStep c (.exit e) { c with exit := some e, exited := true, credit := 0 } [] []
  /- RFC 4254 section 6.10. Engine policy: the notice follows all queued
     data (hq). Sending it makes a CLOSE owed (`closeOwed`). -/
  | sendExit (c e) (he : c.exit = some e) (hq : c.queued = 0)
      (hconfirm : c.confirmed = true) (hc : c.sentClose = false) (hr : c.reset = false) :
      ChannelStep c .sendExit { c with exit := none, closeOwed := true } [.exit c.peer e] []

/- RFC 4254 section 5.1: an open this side has not confirmed is answered,
   when aborted, with OPEN_FAILURE and never with CLOSE; a confirmed
   channel is aborted with CLOSE, or with nothing when CLOSE is already out. -/
theorem reset_answers_open (c d : Channel) (o a) (h : ChannelStep c .reset d o a) :
    (c.confirmed = false → (∃ r, o = [.openFailure c.peer r]) ∧ d.Terminal) ∧
      (c.confirmed = true → o = if c.sentClose then [] else [.close c.peer]) := by
  cases h
  case resetUnconfirmed r h _ _ _ => exact ⟨fun _ => ⟨⟨r, rfl⟩, rfl, rfl⟩, by simp [h]⟩
  case reset h _ _ => exact ⟨by simp [h], fun _ => rfl⟩

/- RFC 4254 section 5.2: window subtraction never wraps; extended data
   consumes precisely the same allowance as ordinary data, and extra data
   past the window takes the window to zero and no further. -/
theorem data_window (c d : Channel) (n : Nat) (kind : Option Nat) (o a)
    (h : ChannelStep c (.data n kind) d o a) :
    n ≤ c.receivePacket ∧ d.receive = c.receive - n := by
  cases h
  all_goals refine ⟨‹_›, ?_⟩
  all_goals (try simp only)
  all_goals omega

/- RFC 4254 section 5.2: only bytes within the window are taken. -/
theorem data_taken_within_window (c d : Channel) (n : Nat) (kind : Option Nat) (o a)
    (h : ChannelStep c (.data n kind) d o a) : d.received ≤ c.received + c.receive := by
  cases h <;> (simp only; omega)

/- RFC 4254 section 5.2: adjustment cannot overflow the uint32 window,
   including bytes reserved but not yet emitted. -/
theorem adjust_bounded (c d : Channel) (n : Nat) (o a)
    (h : ChannelStep c (.adjust n) d o a) : d.send + d.queued < modulus := by
  cases h <;> ((try simp only); omega)

/- RFC 4254 sections 5.2 and 5.3: no data is emitted without confirmation,
   beyond the peer packet allowance, or after a peer close or local reset. -/
theorem emission_safe (c d : Channel) (n : Nat) (o a)
    (h : ChannelStep c (.emit n) d o a) :
    c.confirmed = true ∧ c.receivedClose = false ∧ c.reset = false ∧
      c.sentEof = false ∧ c.sentClose = false ∧
      0 < n ∧ n ≤ c.queued ∧ n ≤ c.packet ∧ n + 9 ≤ 32768 := by
  cases h with
  | emit _ kind n rest hconfirm hc he hclose hr hn hw hs hseg hp ht =>
    refine ⟨hconfirm, hc, hr, he, hclose, hn, hw, hp, ?_⟩
    cases kind <;> simp [chunkHeader] at ht <;> omega

/- RFC 4254 sections 5.2 and 6.6: a packet carries the type of the
   segment its bytes come from, and no more bytes than that segment. -/
theorem emission_typed (c d : Channel) (n : Nat) (o a)
    (h : ChannelStep c (.emit n) d o a) :
    ∃ kind m rest, c.outgoing = (kind, m) :: rest ∧ n ≤ m ∧ o = [chunk c.peer kind n] := by
  cases h
  exact ⟨_, _, _, ‹_›, ‹_›, rfl⟩

/- RFC 4254 section 5.3: peer close requires our close unless already sent. -/
theorem close_handshake (c d : Channel) (o a)
    (h : ChannelStep c .close d o a) :
    d.Terminal ∧ o = (if c.sentClose then [] else [.close c.peer]) := by
  cases h
  simp [Channel.Terminal]

/- RFC 4254 section 5.3: once CLOSE has gone both ways the peer "may then
   reuse the channel number", so a closed channel sends nothing more to it. -/
theorem terminal_silent (c d : Channel) (m o a) (h : ChannelStep c m d o a)
    (ht : c.Terminal) : o = [] := by
  obtain ⟨hs, hr⟩ := ht
  cases h <;> simp_all

/- RFC 4254 section 5.3: EOF does not spend window or close either direction. -/
theorem eof_preserves_window (c d : Channel) (o a) (h : ChannelStep c .eof d o a) :
    d.send = c.send ∧ d.receive = c.receive ∧ d.sentClose = c.sentClose ∧
      d.receivedClose = c.receivedClose := by cases h; simp

/- RFC 4254 section 5.2: reserving outgoing data preserves the sum of
   unreserved and queued window bytes, without spending the window twice. -/
theorem send_reserves_window (c d : Channel) (n : Nat) (kind : Option Nat) (o a)
    (h : ChannelStep c (.send n kind) d o a) : d.send + d.queued = c.send + c.queued := by
  cases h
  simp only
  omega

/- RFC 4254 section 5.2: all channel transitions preserve both uint32 window
   bounds, packet limits, and the fixed receive/send storage budgets. -/
theorem channel_valid_preserved (c d : Channel) (m o a)
    (h : ChannelStep c m d o a) (hc : c.Valid) : d.Valid := by
  rcases hc with ⟨hlocal, hpeer, hsend, hreceive, hpmax, hrp, hrpmax, hcredit, hqueue, hbuffer⟩
  cases h <;> simp_all [Channel.Valid, bufferedBytes] <;> try omega
  all_goals (split_ifs <;> simp_all <;> omega)

/- RFC 4254 section 5.2: counters used for progress never go backwards. -/
theorem emitted_monotone (c d : Channel) (m o a)
    (h : ChannelStep c m d o a) : c.emitted ≤ d.emitted := by
  cases h <;> simp_all

/- RFC 4254 sections 5.4 and 6.5: application approval is filtered through
   protocol constraints at reply time, since an older start may have won. -/
def acceptRequest (request : Request) (started proposed : Bool) : Bool :=
  proposed && request != .unsupported && (!request.starts || !started)

/- RFC 4254 section 6.5. -/
theorem accepted_start (request : Request) (started proposed : Bool)
    (h : acceptRequest request started proposed = true)
    (hs : request.starts = true) : started = false := by
  simp_all [acceptRequest]

/- RFC 4254 sections 4, 5.4 and 7; RFC 4252 section 5. What a pending
   decision is about: a password, a channel request, a channel the peer
   opened, or a global request. -/
inductive Question where
  | password
  | request (localId : Nat) (request : Request)
  | «open» (localId : Nat) (kind : OpenKind)
  | global (request : Global)
  deriving DecidableEq

/- RFC 4254 sections 4 and 5.4: replies keep request order per owner.
   Global requests form one owner; each channel is its own owner. A channel
   the peer is opening answers its open on its own (section 5.1), apart
   from the requests of any open channel. -/
inductive Owner where
  | password
  | global
  | channel (localId : Nat)
  | opening (localId : Nat)
  deriving DecidableEq

/- Which application command answers a decision. -/
inductive Decision where
  | password | channel | global
  deriving DecidableEq

def Question.owner : Question → Owner
  | .password => .password
  | .request id _ => .channel id
  | .open id _ => .opening id
  | .global _ => .global

def Question.decision : Question → Decision
  | .password => .password
  | .request _ _ | .open _ _ => .channel
  | .global _ => .global

/- RFC 4254 sections 4 and 5.4; RFC 4252 section 5. Pending names and
   deadlines are engine policy. Reply order is per owner, not global across
   channels. Bound is the port an accepted port-0 forward reports. Before
   counts the refusals owed to global requests that arrived ahead of this
   reply-wanted one without a decision; they leave before its reply. For a
   password request it counts the USERAUTH_FAILUREs owed to the requests
   ahead of it that found no room (RFC 4252 section 5). -/
structure Pending where
  id : Nat
  question : Question
  wantReply : Bool
  reported : Bool := false
  answer : Option Bool := none
  bound : Nat := 0
  before : Nat := 0
  deadline : Nat
  bytes : Nat := 0

def Pending.owner (q : Pending) : Owner := q.question.owner

/- RFC 4254 section 4: a global request whose answer goes to the peer. -/
def Pending.repliedGlobal (q : Pending) : Bool :=
  q.wantReply && match q.question with
    | .global _ => true
    | _ => false

/- RFC 4254 section 5.4: a request on the given channel whose answer goes
   to the peer. -/
def Pending.repliedRequest (localId : Nat) (q : Pending) : Bool :=
  q.wantReply && match q.question with
    | .request id _ => id == localId
    | _ => false

/- RFC 4254 section 5.4: "Otherwise, the recipient responds with either
   SSH_MSG_CHANNEL_SUCCESS, SSH_MSG_CHANNEL_FAILURE, or request-specific
   continuation messages." Before this side's CLOSE leaves, every
   reply-wanted request still pending on the channel gets FAILURE, in
   request order. A reply cannot follow the CLOSE: messages arrive in
   order, the peer answers our CLOSE with its own, and section 5.3 says
   "The channel is considered closed for a party when it has both sent and
   received SSH_MSG_CHANNEL_CLOSE, and the party may then reuse the channel
   number", so a reply sent after CLOSE could reach another channel. -/
def flushReplies (pending : List Pending) (c : Channel) : List Output :=
  (pending.filter (Pending.repliedRequest c.localId)).map (fun _ => .requestReply c.peer false)

/- RFC 4254 sections 4, 5.1, 5.4 and 7: what the application is told. -/
def Pending.delivery (q : Pending) : Delivery :=
  match q.question with
  | .password => .password q.id
  | .request id r => if r.notice then .notice id r else .request q.id id r
  | .open id k => .open q.id id k
  | .global g => .global q.id g

/- RFC 4253 section 6.1; RFC 4254 section 5.4. Pending payload storage
   is bounded by the engine's 35016-byte arena independently of slot count. -/
def pendingBytes (pending : List Pending) : Nat := (pending.map Pending.bytes).sum

/- RFC 4254 sections 4 and 5.4. -/
def FirstPending (q : Pending) (pending : List Pending) : Prop :=
  q ∈ pending ∧ ∀ old ∈ pending, old.owner = q.owner → q.id ≤ old.id

/- RFC 4254 sections 4 and 5.4: two distinct requests of one owner cannot
   both be the first reply. Other channels need not wait for this owner. -/
theorem first_pending_unique (a b : Pending) (pending : List Pending)
    (ha : FirstPending a pending) (hb : FirstPending b pending)
    (ho : a.owner = b.owner) : a.id = b.id := by
  have hab := ha.2 b hb.1 ho.symm
  have hba := hb.2 a ha.1 ho
  omega

/- RFC 4254 section 7.2: a direct-tcpip channel the peer opened, holding
   its local number while the application decides. -/
structure Proposed where
  localId : Nat
  peer : Nat
  window : Nat
  packet : Nat

/- RFC 4254 sections 5.1 and 7.2: a channel this side opens, named by the
   application's token, until the peer confirms or refuses it. -/
structure Asking where
  localId : Nat
  token : Nat
  kind : OpenKind
  sent : Bool := false

/- RFC 4253 sections 4, 7, 10, 11; RFC 4254 sections 4, 5 and 6. Inputs
   distinguish what the peer sent (`Input.wire`), application commands, and
   the engine's own output and delivery steps. -/
inductive Input where
  | transport (message : Message)
  | identification (line : Identification)
  | sendKeys
  | password (bytes : Nat) (supported : Bool)
  | reported (id : Nat)
  | decision (kind : Decision) (id : Nat) (accepted : Bool) (port : Nat)
  | answer (id : Nat)
  | tick (now : Nat)
  | «open» (kind : OpenKind) (peer window packet bytes : Nat)
  | channel (localId : Nat) (message : ChannelMessage)
  | request (localId : Nat) (request : Request) (wantReply : Bool) (bytes : Nat)
  | globalRequest (request : Global) (wantReply : Bool) (bytes : Nat)
  | localOpen (token : Nat) (kind : OpenKind)
  | openSent (localId : Nat)
  | openConfirmed (localId peer window packet : Nat)
  | openFailed (localId reason : Nat)
  | retire (localId : Nat)
  | refuse
  | disconnect

/- The inputs that are a binary packet from the peer. The peer's
   identification line is not a packet (RFC 4253 section 4.2). -/
def Input.wire : Input → Bool
  | .transport (.version _ _) => false
  | .transport _ | .password .. | .«open» .. | .request .. | .globalRequest ..
  | .openConfirmed .. | .openFailed .. => true
  | .channel _ m => match m with
    | .adjust _ | .data _ _ | .eof | .close => true
    | _ => false
  | _ => false

/- RFC 4253 section 8: a decoded KEXINIT must carry the payload it was
   decoded from, since that payload is I_C in the exchange hash. -/
def Input.Carries (i : Input) (payload : List UInt8) : Prop :=
  ∀ o p, i = .transport (.algorithms o p) → p = payload

/- The wire format. RFC 4251 section 5 gives the data types; RFC 4253
   section 12, RFC 4252 section 6, RFC 4254 section 9 and RFC 5656
   section 7 the message numbers; each message's own section its fields. -/

/- RFC 4251 section 5: text goes out as its ISO-10646 UTF-8 bytes, and a
   US-ASCII name as its ASCII bytes. -/
def utf8 (s : String) : List UInt8 := s.toUTF8.data.toList

/- RFC 4251 section 5: "The value 0 represents FALSE, and the value 1
   represents TRUE"; "applications MUST NOT store values other than 0 and
   1". -/
def boolean (b : Bool) : UInt8 := if b then 1 else 0

/- RFC 4251 section 5: "All non-zero values MUST be interpreted as TRUE". -/
def truth (b : UInt8) : Bool := b != 0

/- RFC 4251 section 5: "A name MUST have a non-zero length, and it MUST
   NOT contain a comma", and the names of a name-list "MUST be in
   US-ASCII". -/
def ListName (n : String) : Prop := n ≠ "" ∧ ∀ ch ∈ n.toList, ch.toNat < 128 ∧ ch ≠ ','

/- RFC 4251 section 5: a name-list is a string holding the names separated
   by commas. -/
def nameList (names : List String) : List UInt8 :=
  sshString (List.intercalate [44] (names.map utf8))

/- RFC 4253 section 7.1: byte SSH_MSG_KEXINIT (20), byte[16] cookie, the
   name-lists kex_algorithms, server_host_key_algorithms, encryption,
   mac and compression algorithms in each direction, the two language
   lists, boolean first_kex_packet_follows, and "uint32 0 (reserved for
   future extension)". -/
def kexInitBytes (cookie : List UInt8) (o : Offer) (langCS langSC : List String)
    (follows : UInt8) (reserved : List UInt8) : List UInt8 :=
  [20] ++ cookie ++ nameList o.kex ++ nameList o.host ++ nameList o.cipherCS ++
    nameList o.cipherSC ++ nameList o.macCS ++ nameList o.macSC ++
    nameList o.compressionCS ++ nameList o.compressionSC ++ nameList langCS ++
    nameList langSC ++ [follows] ++ reserved

/- RFC 4253 section 7.1: the KEXINIT this server sends, with empty language
   lists, first_kex_packet_follows as 0 or 1, and the reserved uint32 0.
   These bytes are I_S in the exchange hash (RFC 4253 section 8). -/
def serverKexInitBytes (k : KexInit) : List UInt8 :=
  kexInitBytes k.cookie k.offer [] [] (boolean k.offer.follows) (be32 0)

/- RFC 4253 section 12, RFC 4252 section 6, RFC 4254 section 9 and RFC
   5656 section 7: the message numbers this server reads. 50 is
   USERAUTH_REQUEST; 51 to 79 are the other authentication numbers. Any
   other number is unrecognized here (RFC 4253 section 11.4). -/
def readNumbers : List Nat :=
  [1, 2, 3, 4, 5, 20, 21, 30] ++ List.range' 50 30 ++ [80, 90, 91, 92, 93, 94, 95, 96, 97, 98]

/- RFC 4254 sections 6.1, 6.3.2 and 7.2: the channel types this
   specification gives fields to. -/
def openTypes : List (List UInt8) :=
  ["session", "direct-tcpip", "forwarded-tcpip", "x11"].map utf8

/- RFC 4254 sections 5.1, 6.1, 6.3.2 and 7.2: the channel type of a
   CHANNEL_OPEN and its "channel type specific data". -/
inductive OpenBody : List UInt8 → List UInt8 → OpenKind → Prop where
  | session : OpenBody (utf8 "session") [] .session
  /- Section 7.2: host to connect, port, originator address and port. -/
  | direct (host originator : List UInt8) (port originatorPort : Nat)
      (h : port < modulus ∧ originatorPort < modulus) :
      OpenBody (utf8 "direct-tcpip")
        (sshString host ++ be32 port ++ sshString originator ++ be32 originatorPort)
        (.direct host port originator originatorPort)
  /- Section 7.2: address and port connected, originator address and port. -/
  | forwarded (address originator : List UInt8) (port originatorPort : Nat)
      (h : port < modulus ∧ originatorPort < modulus) :
      OpenBody (utf8 "forwarded-tcpip")
        (sshString address ++ be32 port ++ sshString originator ++ be32 originatorPort)
        (.forwarded address port originator originatorPort)
  /- Section 6.3.2: originator address and port. -/
  | x11 (originator : List UInt8) (originatorPort : Nat) (h : originatorPort < modulus) :
      OpenBody (utf8 "x11") (sshString originator ++ be32 originatorPort)
        (.x11 originator originatorPort)
  | other (name rest : List UInt8) (h : name ∉ openTypes) : OpenBody name rest .other

/- RFC 4254 section 7.1: the global requests with fields here. -/
def globalNames : List (List UInt8) := ["tcpip-forward", "cancel-tcpip-forward"].map utf8

/- RFC 4254 sections 4 and 7.1: a global request name and its data. -/
inductive GlobalBody : List UInt8 → List UInt8 → Global → Prop where
  | forward (address : List UInt8) (port : Nat) (h : port < modulus) :
      GlobalBody (utf8 "tcpip-forward") (sshString address ++ be32 port) (.tcpipForward address port)
  | cancel (address : List UInt8) (port : Nat) (h : port < modulus) :
      GlobalBody (utf8 "cancel-tcpip-forward") (sshString address ++ be32 port)
        (.cancelForward address port)
  | other (name rest : List UInt8) (h : name ∉ globalNames) : GlobalBody name rest .other

/- RFC 4254 section 6: the channel requests with fields here. -/
def requestNames : List (List UInt8) :=
  ["pty-req", "x11-req", "env", "shell", "exec", "subsystem", "window-change", "signal"].map utf8

/- RFC 4254 sections 6.2, 6.3.1, 6.4, 6.5, 6.7 and 6.9: a channel request
   type and its "type-specific data". Every other type, among them
   xon-xoff, exit-status and exit-signal (sections 6.8 and 6.10, which a
   server does not receive), is unsupported. -/
inductive RequestBody : List UInt8 → List UInt8 → Request → Prop where
  /- Section 6.2: TERM, width and height in characters, then in pixels,
     and the encoded terminal modes. -/
  | pty (terminal : String) (columns rows width height : Nat) (modes : List UInt8)
      (h : columns < modulus ∧ rows < modulus ∧ width < modulus ∧ height < modulus) :
      RequestBody (utf8 "pty-req")
        (sshString (utf8 terminal) ++ be32 columns ++ be32 rows ++ be32 width ++ be32 height ++
          sshString modes)
        (.pty terminal (Axis.of columns width) (Axis.of rows height) modes)
  /- Section 6.3.1: single connection, protocol, cookie, screen number. -/
  | x11 (single : UInt8) (protocol cookie : List UInt8) (screen : Nat) (h : screen < modulus) :
      RequestBody (utf8 "x11-req") (single :: (sshString protocol ++ sshString cookie ++ be32 screen))
        (.x11 (truth single) protocol cookie screen)
  /- Section 6.4. -/
  | env (name value : List UInt8) :
      RequestBody (utf8 "env") (sshString name ++ sshString value) (.env name value)
  /- Section 6.5. -/
  | shell : RequestBody (utf8 "shell") [] .shell
  | exec (command : List UInt8) : RequestBody (utf8 "exec") (sshString command) (.exec command)
  | subsystem (name : String) :
      RequestBody (utf8 "subsystem") (sshString (utf8 name)) (.subsystem name)
  /- Section 6.7: columns, rows, width and height in pixels. -/
  | windowChange (columns rows width height : Nat)
      (h : columns < modulus ∧ rows < modulus ∧ width < modulus ∧ height < modulus) :
      RequestBody (utf8 "window-change") (be32 columns ++ be32 rows ++ be32 width ++ be32 height)
        (.windowChange (Axis.of columns width) (Axis.of rows height))
  /- Section 6.9: the signal name without the "SIG" prefix. -/
  | signal (name : String) : RequestBody (utf8 "signal") (sshString (utf8 name)) (.signal name)
  | other (name rest : List UInt8) (h : name ∉ requestNames) : RequestBody name rest .unsupported

/- What a received payload encodes. Each constructor is one message layout
   from its RFC section; a payload with a number this server reads but
   bytes that fit no layout encodes nothing and is malformed. -/
inductive Decodes : List UInt8 → Input → Prop where
  /- RFC 4253 section 11.1: reason code, description, language tag. -/
  | disconnect (reason : Nat) (description language : List UInt8) :
      Decodes ([1] ++ be32 reason ++ sshString description ++ sshString language)
        (.transport .disconnect)
  /- RFC 4253 section 11.2. -/
  | ignore (data : List UInt8) : Decodes ([2] ++ sshString data) (.transport .ignore)
  /- RFC 4253 section 11.4: the rejected packet's sequence number. -/
  | unimplemented (sequence : Nat) : Decodes ([3] ++ be32 sequence) (.transport .unimplemented)
  /- RFC 4253 section 11.3: always_display, message, language tag. -/
  | debug (display : UInt8) (message language : List UInt8) :
      Decodes ([4, display] ++ sshString message ++ sshString language) (.transport .debug)
  /- RFC 4253 section 10: the service name. -/
  | service (name : String) : Decodes ([5] ++ sshString (utf8 name)) (.transport (.service name))
  /- RFC 4253 section 7.1. The reserved field is read whatever it holds;
     the server sends 0. -/
  | algorithms (cookie reserved : List UInt8) (o : Offer) (langCS langSC : List String)
      (follows : UInt8) (hc : cookie.length = 16) (hr : reserved.length = 4)
      (hn : ∀ n ∈ o.kex ++ o.host ++ o.cipherCS ++ o.cipherSC ++ o.macCS ++ o.macSC ++
        o.compressionCS ++ o.compressionSC ++ langCS ++ langSC, ListName n)
      (hf : o.follows = truth follows) :
      Decodes (kexInitBytes cookie o langCS langSC follows reserved)
        (.transport (.algorithms o (kexInitBytes cookie o langCS langSC follows reserved)))
  /- RFC 5656 section 4 as RFC 8731 section 3 uses it: SSH_MSG_KEX_ECDH_INIT
     (30) carries Q_C. -/
  | exchange (clientKey : List UInt8) :
      Decodes ([30] ++ sshString clientKey) (.transport (.exchange clientKey))
  /- RFC 4253 section 7.3. -/
  | newKeys : Decodes [21] (.transport .newKeys)
  /- RFC 4252 sections 5 and 8: user name, service name, method name and
     the method's fields. The request is one this server can decide when
     the service is "ssh-connection" (RFC 4254 section 1) and the method
     is "password" with boolean FALSE and the password; any other request
     is refused at once. The input carries the payload size. -/
  | password (p user service method rest : List UInt8) (supported : Bool)
      (hp : p = [50] ++ sshString user ++ sshString service ++ sshString method ++ rest)
      (hs : supported = true ↔ service = utf8 "ssh-connection" ∧ method = utf8 "password" ∧
        ∃ secret, rest = 0 :: sshString secret) :
      Decodes p (.password p.length supported)
  /- RFC 4252 section 6: numbers 51 to 79, which only a server sends. -/
  | authOther (n : UInt8) (rest : List UInt8) (h : 51 ≤ n.toNat ∧ n.toNat ≤ 79) :
      Decodes (n :: rest) (.transport .authOther)
  /- RFC 4254 section 4: request name, want reply, request data. -/
  | globalRequest (p name rest : List UInt8) (reply : UInt8) (g : Global)
      (body : GlobalBody name rest g) (hp : p = [80] ++ sshString name ++ [reply] ++ rest) :
      Decodes p (.globalRequest g (truth reply) p.length)
  /- RFC 4254 section 5.1: channel type, sender channel, initial window
     size, maximum packet size, type-specific data. -/
  | «open» (p name rest : List UInt8) (kind : OpenKind) (peer window packet : Nat)
      (body : OpenBody name rest kind)
      (h : peer < modulus ∧ window < modulus ∧ packet < modulus)
      (hp : p = [90] ++ sshString name ++ be32 peer ++ be32 window ++ be32 packet ++ rest) :
      Decodes p (.«open» kind peer window packet p.length)
  /- RFC 4254 section 5.1: recipient, sender, window, packet size, and any
     type-specific data. -/
  | openConfirmed (localId peer window packet : Nat) (rest : List UInt8)
      (h : localId < modulus ∧ peer < modulus ∧ window < modulus ∧ packet < modulus) :
      Decodes ([91] ++ be32 localId ++ be32 peer ++ be32 window ++ be32 packet ++ rest)
        (.openConfirmed localId peer window packet)
  /- RFC 4254 section 5.1: recipient, reason code, description, language. -/
  | openFailed (localId reason : Nat) (description language : List UInt8)
      (h : localId < modulus ∧ reason < modulus) :
      Decodes ([92] ++ be32 localId ++ be32 reason ++ sshString description ++ sshString language)
        (.openFailed localId reason)
  /- RFC 4254 section 5.2: recipient and bytes to add. -/
  | adjust (localId bytes : Nat) (h : localId < modulus ∧ bytes < modulus) :
      Decodes ([93] ++ be32 localId ++ be32 bytes) (.channel localId (.adjust bytes))
  /- RFC 4254 section 5.2: recipient and data. -/
  | data (localId : Nat) (d : List UInt8) (h : localId < modulus) :
      Decodes ([94] ++ be32 localId ++ sshString d) (.channel localId (.data d.length none))
  /- RFC 4254 section 5.2: recipient, data_type_code and data. -/
  | extended (localId code : Nat) (d : List UInt8) (h : localId < modulus ∧ code < modulus) :
      Decodes ([95] ++ be32 localId ++ be32 code ++ sshString d)
        (.channel localId (.data d.length (some code)))
  /- RFC 4254 section 5.3. -/
  | eof (localId : Nat) (h : localId < modulus) :
      Decodes ([96] ++ be32 localId) (.channel localId .eof)
  | close (localId : Nat) (h : localId < modulus) :
      Decodes ([97] ++ be32 localId) (.channel localId .close)
  /- RFC 4254 section 5.4: recipient, request type, want reply,
     type-specific data. -/
  | request (p name rest : List UInt8) (localId : Nat) (reply : UInt8) (r : Request)
      (body : RequestBody name rest r) (h : localId < modulus)
      (hp : p = [98] ++ be32 localId ++ sshString name ++ [reply] ++ rest) :
      Decodes p (.request localId r (truth reply) p.length)
  /- RFC 4253 section 11.4: a number below 80 this server does not read is
     an unrecognized message, whatever follows it. -/
  | unknown (n : UInt8) (rest : List UInt8) (h : n.toNat ∉ readNumbers) (hl : n.toNat < 80) :
      Decodes (n :: rest) (.transport .unknown)
  /- RFC 4252 section 6: a number of 80 or more this server does not read,
     whatever follows it. Whether it is an error or unrecognized depends on
     whether authentication is complete (`TransportStep.lateEarly`,
     `TransportStep.lateUnknown`). -/
  | lateUnknown (n : UInt8) (rest : List UInt8) (h : n.toNat ∉ readNumbers)
      (hl : 80 ≤ n.toNat) :
      Decodes (n :: rest) (.transport .lateUnknown)

/- The payload of each message the server sends, from its RFC section. A
   choice the RFC leaves (a description text, the data bytes) is a
   parameter. The identification line is not a packet and has no payload. -/
inductive Encodes : Output → List UInt8 → Prop where
  /- RFC 4253 section 7.1. -/
  | algorithms (k : KexInit) : Encodes (.algorithms k) (serverKexInitBytes k)
  /- RFC 5656 section 4: SSH_MSG_KEX_ECDH_REPLY (31), K_S, Q_S, signature. -/
  | exchangeReply (hostKey serverKey signature : List UInt8) :
      Encodes (.exchangeReply hostKey serverKey signature)
        ([31] ++ sshString hostKey ++ sshString serverKey ++ sshString signature)
  /- RFC 4253 section 7.3. -/
  | newKeys : Encodes .newKeys [21]
  /- RFC 4253 section 10. -/
  | serviceAccept (name : String) : Encodes (.serviceAccept name) ([6] ++ sshString (utf8 name))
  /- RFC 4252 section 5.1: SSH_MSG_USERAUTH_SUCCESS. -/
  | success : Encodes (.authentication true) [52]
  /- RFC 4252 section 5.1: USERAUTH_FAILURE with the methods that can
     continue and partial success, which "MUST be FALSE if the request was
     not successfully processed". Section 5.2: "none" is not listed. -/
  | failure : Encodes (.authentication false) ([51] ++ nameList ["password"] ++ [boolean false])
  /- RFC 4253 section 11.4. -/
  | unimplemented (sequence : Nat) : Encodes (.unimplemented sequence) ([3] ++ be32 sequence)
  /- RFC 4253 section 11.1: reason code, a UTF-8 description, a language tag. -/
  | disconnect (reason : Reason) (description language : List UInt8)
      (hd : Utf8 description) (hl : LanguageTag language) :
      Encodes (.disconnect reason)
        ([1] ++ be32 reason.code ++ sshString description ++ sshString language)
  /- RFC 4254 section 5.1. -/
  | openConfirmation (peer localId window packet : Nat) :
      Encodes (.openConfirmation peer localId window packet)
        ([91] ++ be32 peer ++ be32 localId ++ be32 window ++ be32 packet)
  | openFailure (peer reason : Nat) (description language : List UInt8)
      (hd : Utf8 description) (hl : LanguageTag language) :
      Encodes (.openFailure peer reason)
        ([92] ++ be32 peer ++ be32 reason ++ sshString description ++ sshString language)
  /- RFC 4254 sections 5.1, 6.3.2 and 7.2: only types with fields here. -/
  | channelOpen (localId window packet : Nat) (kind : OpenKind) (name rest : List UInt8)
      (body : OpenBody name rest kind) (hk : kind ≠ .other) :
      Encodes (.channelOpen localId window packet kind)
        ([90] ++ sshString name ++ be32 localId ++ be32 window ++ be32 packet ++ rest)
  /- RFC 4254 section 6.10: "exit-status" with want reply FALSE. -/
  | exitStatus (peer status : Nat) :
      Encodes (.exit peer (.status status))
        ([98] ++ be32 peer ++ sshString (utf8 "exit-status") ++ [boolean false] ++ be32 status)
  /- RFC 4254 section 6.10: "exit-signal" with want reply FALSE, the
     signal name, core dumped, the message and its language tag. -/
  | exitSignal (peer : Nat) (name : String) (core : Bool) (message language : List UInt8) :
      Encodes (.exit peer (.signal name core message language))
        ([98] ++ be32 peer ++ sshString (utf8 "exit-signal") ++ [boolean false] ++
          sshString (utf8 name) ++ [boolean core] ++ sshString message ++ sshString language)
  /- RFC 4254 sections 4 and 7.1: REQUEST_SUCCESS, with the bound port
     only for a port-0 bind; REQUEST_FAILURE. -/
  | bound (port : Nat) : Encodes (.globalReply true (some port)) ([81] ++ be32 port)
  | accepted : Encodes (.globalReply true none) [81]
  | refused : Encodes (.globalReply false none) [82]
  /- RFC 4254 sections 5.2 and 6.6: the data is the application's bytes. -/
  | data (peer : Nat) (d : List UInt8) :
      Encodes (.data peer d.length) ([94] ++ be32 peer ++ sshString d)
  | extendedData (peer code : Nat) (d : List UInt8) :
      Encodes (.extendedData peer code d.length) ([95] ++ be32 peer ++ be32 code ++ sshString d)
  | windowAdjust (peer bytes : Nat) :
      Encodes (.windowAdjust peer bytes) ([93] ++ be32 peer ++ be32 bytes)
  /- RFC 4254 section 5.3. -/
  | eof (peer : Nat) : Encodes (.eof peer) ([96] ++ be32 peer)
  | close (peer : Nat) : Encodes (.close peer) ([97] ++ be32 peer)
  /- RFC 4254 section 5.4: CHANNEL_SUCCESS (99) or CHANNEL_FAILURE (100). -/
  | requestReply (peer : Nat) (ok : Bool) :
      Encodes (.requestReply peer ok) ([if ok then 99 else 100] ++ be32 peer)

/- The primitives and codecs the specification takes as given. Each field
   names the document that defines it. -/
structure Config where
  /- FIPS 180-4 SHA-256, the HASH of curve25519-sha256 (RFC 8731 section 3). -/
  sha256 : List UInt8 → List UInt8
  /- RFC 7748 section 5: X25519(scalar, u-coordinate). -/
  x25519 : List UInt8 → List UInt8 → List UInt8
  /- RFC 8709 section 4: K_S, the server's ssh-ed25519 public key blob. -/
  hostKey : List UInt8
  /- RFC 8709 section 6: the ssh-ed25519 signature blob over the given bytes. -/
  sign : List UInt8 → List UInt8
  /- The payload of each message the server sends. -/
  encode : Output → List UInt8
  /- Every message with an RFC layout is written in it (`Encodes`). -/
  encodes : ∀ o, (∃ p, Encodes o p) → Encodes o (encode o)
  /- The decoded input of a received payload, or none when it is malformed. -/
  decode : List UInt8 → Option Input
  /- What decode returns is what the bytes encode. -/
  decodeSound : ∀ p i, decode p = some i → Decodes p i
  /- Every payload that fits the 32768 bytes of RFC 4253 section 6.1 and
     encodes a message is decoded to it. -/
  decodeComplete : ∀ p i, p.length ≤ 32768 → Decodes p i → decode p = some i
  /- RFC 4253 section 4.2: the fields of a received identification line. -/
  parseLine : List UInt8 → Option Identification
  /- RFC 5647 section 7 as aes128-gcm@openssh.com uses it: the frame of
     received bytes under the given keys and sequence number, or none when
     the tag does not verify. -/
  openFrame : Keys → Nat → List UInt8 → Option Frame

/- RFC 4253 sections 7.1 and 8: the KEXINIT on the wire is exactly the
   bytes that enter the exchange hash as I_S. -/
theorem encode_kexinit (c : Config) (k : KexInit) :
    c.encode (.algorithms k) = serverKexInitBytes k := by
  have h := c.encodes _ ⟨_, .algorithms k⟩
  generalize c.encode (.algorithms k) = p at h
  cases h
  rfl

/- RFC 4253 section 11.4: a payload whose message number below 80 this
   server does not read decodes as an unrecognized message, which
   `TransportStep.unknown` answers with SSH_MSG_UNIMPLEMENTED. -/
theorem unrecognized_decodes (c : Config) (n : UInt8) (rest : List UInt8)
    (hn : n.toNat ∉ readNumbers) (h80 : n.toNat < 80) (hl : (n :: rest).length ≤ 32768) :
    c.decode (n :: rest) = some (.transport .unknown) :=
  c.decodeComplete _ _ hl (.unknown n rest hn h80)

/- RFC 4252 section 6: a payload whose message number of 80 or more this
   server does not read decodes as `lateUnknown`. -/
theorem late_decodes (c : Config) (n : UInt8) (rest : List UInt8)
    (hn : n.toNat ∉ readNumbers) (h80 : 80 ≤ n.toNat) (hl : (n :: rest).length ≤ 32768) :
    c.decode (n :: rest) = some (.transport .lateUnknown) :=
  c.decodeComplete _ _ hl (.lateUnknown n rest hn h80)

/- Every decoded payload is a binary packet input. -/
theorem decoded_wire (c : Config) (p : List UInt8) (i : Input) (h : c.decode p = some i) :
    i.wire = true := by
  cases c.decodeSound p i h <;> rfl

/- RFC 4253 section 8: a decoded KEXINIT carries its own payload. -/
theorem decoded_carries (c : Config) (p : List UInt8) (i : Input) (h : c.decode p = some i) :
    i.Carries p := by
  intro o q hi
  have hs := c.decodeSound p i h
  subst hi
  cases hs
  rfl

/- RFC 4253 section 11.1: what a connection that fails may send before it
   closes. "All implementations ... SHOULD be able to send this message":
   sending DISCONNECT with the reason is allowed, closing silently too. -/
def Farewell (reason : Reason) (outputs : List Output) : Prop :=
  outputs = [] ∨ outputs = [.disconnect reason]

/- RFC 4253 section 4.2: "All packets following the identification string
   SHALL use the binary packet protocol". Before this server's own line has
   gone out, a binary packet would be read as a broken identification
   line, so a failing connection then closes silently. -/
def FarewellAfter (sent : Bool) (reason : Reason) (outputs : List Output) : Prop :=
  outputs = [] ∨ (sent = true ∧ outputs = [.disconnect reason])

/- RFC 8731 section 3: the shared secret every abort compares against. -/
def zeroSecret : List UInt8 := List.replicate 32 0

/- RFC 8731 section 3 and RFC 5656 section 4: the server's ephemeral key
   Q_S and the shared secret X for an ephemeral scalar. -/
def serverKey (c : Config) (scalar : List UInt8) : List UInt8 := c.x25519 scalar basepoint

def sharedSecret (c : Config) (scalar clientKey : List UInt8) : List UInt8 :=
  c.x25519 scalar clientKey

/- RFC 5656 section 4 as RFC 8731 section 3 uses it: "The exchange hash H
   is computed as the hash of the concatenation of" V_C and V_S (CR and LF
   excluded), I_C and I_S (KEXINIT payloads), K_S, Q_C, Q_S as strings, and
   the mpint K (RFC 8731 section 3.1). -/
def exchangeHash (c : Config) (t : Transport) (clientKey scalar : List UInt8) : List UInt8 :=
  c.sha256 (sshString t.clientLine ++ sshString t.serverLine ++ sshString t.clientKexInit ++
    sshString ((t.serverKexInit.map serverKexInitBytes).getD []) ++
    sshString c.hostKey ++ sshString clientKey ++ sshString (serverKey c scalar) ++
    mpintUnsigned (sharedSecret c scalar clientKey))

/- RFC 5656 section 4: SSH_MSG_KEX_ECDH_REPLY carries K_S, Q_S and the
   signature on H (RFC 8709 section 6). -/
def exchangeReply (c : Config) (t : Transport) (clientKey scalar : List UInt8) : Output :=
  .exchangeReply c.hostKey (serverKey c scalar) (c.sign (exchangeHash c t clientKey scalar))

/- RFC 4253 sections 7.2 and 7.3: after the exchange the session
   identifier is fixed and the next keys are derived from K, H and the
   session identifier. -/
def afterExchange (c : Config) (t : Transport) (clientKey scalar : List UInt8) : Transport :=
  let h := exchangeHash c t clientKey scalar
  let session := (sessionAfter t.session h).getD h
  { t with
    phase := .newKeys,
    session := some session,
    next := some (deriveKeys c.sha256 (mpintUnsigned (sharedSecret c scalar clientKey)) h session) }

/- RFC 4253 sections 7.1, 9 and 10; RFC 8731 section 3. After KEXINIT,
   higher layer output is suspended until our NEWKEYS. This subset waits for
   both NEWKEYS before it sends higher layer messages; the peer's NEWKEYS
   always completes the switch, so higher layer input that follows it is
   taken (`Step.receiveSendKeys`). NEWKEYS and the peer's identification
   are `Step` rules. -/
inductive TransportStep (c : Config) : Transport → Message → Transport → List Output → Prop where
  /- RFC 4253 section 4.2: KEXINIT follows the version exchange. Waiting for
     the client's line before sending it is a permitted order. -/
  | version (t v line k) (hp : t.phase = .version) (hs : t.sentIdentification = true)
      (hv : v.Valid) (hk : k.Ours) :
      TransportStep c t (.version v line)
        { t with phase := .algorithms, clientLine := line, serverKexInit := some k }
        [.algorithms k]
  /- RFC 4253 sections 7.1 and 9: the client's KEXINIT; during a re-exchange
     the server answers with its own. -/
  | algorithms (t o payload k) (hp : t.phase = .algorithms ∨ t.phase.Established)
      (ha : o.Agreed) (hk : k.Ours) :
      TransportStep c t (.algorithms o payload) { t with
        phase := .exchange,
        resume := if t.phase = .algorithms then t.resume else t.phase,
        epoch := t.epoch + 1,
        sentNewKeys := false,
        receivedNewKeys := false,
        discardGuess := o.WrongGuess,
        clientKexInit := payload,
        serverKexInit := if t.phase = .algorithms then t.serverKexInit else some k }
        (if t.phase = .algorithms then [] else [.algorithms k])
  /- RFC 4253 section 7.1: "the connection fails, and both sides MUST
     disconnect." -/
  | noAlgorithms (t o payload outputs) (hp : t.phase = .algorithms ∨ t.phase.Established)
      (ha : ¬o.Agreed) (hf : Farewell .keyExchangeFailed outputs) :
      TransportStep c t (.algorithms o payload) { t with phase := .closed } outputs
  /- RFC 8731 section 3 and RFC 5656 section 4: a public key of the expected
     32 bytes and a nonzero shared secret complete the exchange. The
     ephemeral scalar is the server's choice. -/
  | exchange (t clientKey scalar) (hp : t.phase = .exchange) (hd : t.discardGuess = false)
      (hs : scalar.length = 32) (hl : clientKey.length = 32)
      (hz : sharedSecret c scalar clientKey ≠ zeroSecret) :
      TransportStep c t (.exchange clientKey) (afterExchange c t clientKey scalar)
        [exchangeReply c t clientKey scalar]
  /- RFC 8731 section 3: "MUST check whether the computed Diffie-Hellman
     shared secret is the all-zero value and abort if so", "MUST also abort
     if the length of the received public keys are not the expected
     lengths", and "An abort for these purposes is defined as a disconnect
     (SSH_MSG_DISCONNECT) of the session and SHOULD use the
     SSH_DISCONNECT_KEY_EXCHANGE_FAILED reason". -/
  | exchangeAbort (t clientKey scalar) (hp : t.phase = .exchange) (hd : t.discardGuess = false)
      (hs : scalar.length = 32)
      (hbad : clientKey.length ≠ 32 ∨ sharedSecret c scalar clientKey = zeroSecret) :
      TransportStep c t (.exchange clientKey) { t with phase := .closed }
        [.disconnect .keyExchangeFailed]
  | service (t name) (hp : t.phase = .service) (hn : name = "ssh-userauth") :
      TransportStep c t (.service name) { t with phase := .authentication } [.serviceAccept name]
  /- RFC 4253 section 10: "If the server rejects the service request, it
     SHOULD send an appropriate SSH_MSG_DISCONNECT message and MUST
     disconnect." -/
  | rejectService (t name) (hp : t.phase = .service) (hn : name ≠ "ssh-userauth") :
      TransportStep c t (.service name) { t with phase := .closed }
        [.disconnect .serviceNotAvailable]
  /- RFC 4253 sections 11.2, 11.3 and 11.4: IGNORE "MUST understand (and
     ignore)"; DEBUG and UNIMPLEMENTED need no answer. -/
  | ignore (t m) (hp : t.phase ≠ .version) (hc : t.phase ≠ .closed)
      (hd : t.discardGuess = false)
      (hm : m = .ignore ∨ m = .debug ∨ m = .unimplemented) :
      TransportStep c t m t []
  /- RFC 4253 section 11.4: "An implementation MUST respond to all
     unrecognized messages with an SSH_MSG_UNIMPLEMENTED message" carrying
     the packet sequence number of the rejected message. -/
  | unknown (t) (hp : t.phase ≠ .version) (hc : t.phase ≠ .closed)
      (hd : t.discardGuess = false) :
      TransportStep c t .unknown t [.unimplemented t.receiveSequence]
  /- RFC 4252 section 6: once authentication is complete, a number of 80 or
     more that this server does not read is unrecognized and is answered
     with SSH_MSG_UNIMPLEMENTED (RFC 4253 section 11.4). -/
  | lateUnknown (t) (hp : t.phase ≠ .version) (hc : t.phase ≠ .closed)
      (hd : t.discardGuess = false) (ha : t.phase = .connection ∨ t.resume = .connection) :
      TransportStep c t .lateUnknown t [.unimplemented t.receiveSequence]
  /- RFC 4252 section 6: "Message numbers of 80 and higher are reserved for
     protocols running after this authentication protocol, so receiving one
     of them before authentication is complete is an error, to which the
     server MUST respond by disconnecting". The numbers this server reads
     (80 and 90 to 98) have no step before authentication, so `Next`
     disconnects on them; this rule covers the rest. -/
  | lateEarly (t outputs) (hp : t.phase ≠ .version) (hc : t.phase ≠ .closed)
      (hd : t.discardGuess = false) (ha : t.phase ≠ .connection ∧ t.resume ≠ .connection)
      (hf : Farewell .protocolError outputs) :
      TransportStep c t .lateUnknown { t with phase := .closed } outputs
  /- RFC 4252 section 5.3: "All authentication related messages received
     after sending [USERAUTH_SUCCESS] SHOULD be silently ignored". The
     connection service runs (or resumes after a re-exchange) only after
     success. -/
  | authIgnored (t) (hc : t.phase ≠ .closed) (hd : t.discardGuess = false)
      (ha : t.phase = .connection ∨ t.resume = .connection) :
      TransportStep c t .authOther t []
  /- RFC 4253 section 11.4: before success the server reads no
     authentication message but USERAUTH_REQUEST, so these are
     unrecognized. -/
  | authUnknown (t) (hp : t.phase ≠ .version) (hc : t.phase ≠ .closed)
      (hd : t.discardGuess = false) (ha : t.phase ≠ .connection ∧ t.resume ≠ .connection) :
      TransportStep c t .authOther t [.unimplemented t.receiveSequence]
  /- RFC 4253 section 11.1: "the recipient MUST NOT accept any data after
     receiving this message". -/
  | disconnect (t) (hc : t.phase ≠ .closed) (hd : t.discardGuess = false) :
      TransportStep c t .disconnect { t with phase := .closed } []

/- RFC 4253 section 11.1: a closed transport accepts no further messages. -/
theorem transport_closed_stuck (c : Config) (t : Transport) (h : t.phase = .closed) :
    ¬∃ m u outputs, TransportStep c t m u outputs := by
  rintro ⟨m, u, outputs, hs⟩
  cases hs <;> simp_all [Phase.Established]

/- RFC 4252 section 6: before authentication is complete, a number of 80
   or more that this server does not read ends the connection. -/
theorem late_before_auth_closes (c : Config) (t u : Transport) (o)
    (h : TransportStep c t .lateUnknown u o)
    (ha : t.phase ≠ .connection ∧ t.resume ≠ .connection) : u.phase = .closed := by
  cases h <;> simp_all

/- RFC 4253 section 7.3: NEWKEYS itself uses the previous outgoing keys. -/
theorem newKeys_uses_old_keys (t : Transport) :
    (emit t .newKeys).epoch = t.outgoing ∧ (emit t .newKeys).keys = t.outgoingKeys :=
  ⟨rfl, rfl⟩

/- RFC 8731 section 3: an all-zero secret or a key of the wrong length
   never completes the exchange; it ends the connection with DISCONNECT
   KEY_EXCHANGE_FAILED. -/
theorem exchange_aborts (c : Config) (t u : Transport) (clientKey : List UInt8) (o)
    (h : TransportStep c t (.exchange clientKey) u o) :
    (clientKey.length = 32 ∧ u.phase = .newKeys) ∨
      (u.phase = .closed ∧ o = [.disconnect .keyExchangeFailed]) := by
  cases h <;> simp_all [afterExchange]

/- RFC 8731 section 3: the completing step had a nonzero secret. -/
theorem exchange_secret_nonzero (c : Config) (t u : Transport) (clientKey : List UInt8) (o)
    (h : TransportStep c t (.exchange clientKey) u o) (hp : u.phase = .newKeys) :
    ∃ scalar, scalar.length = 32 ∧ clientKey.length = 32 ∧
      sharedSecret c scalar clientKey ≠ zeroSecret ∧ u = afterExchange c t clientKey scalar ∧
      o = [exchangeReply c t clientKey scalar] := by
  cases h
  case exchange =>
    rename_i scalar _ _ hs hl hz
    exact ⟨scalar, hs, hl, hz, rfl, rfl⟩
  all_goals simp_all

/- RFC 4253 sections 7.2 and 8: the reply is signed over the exchange hash
   of exactly the recorded lines, KEXINIT payloads, keys and secret. -/
theorem reply_signs_hash (c : Config) (t : Transport) (clientKey scalar : List UInt8) :
    exchangeReply c t clientKey scalar =
      .exchangeReply c.hostKey (c.x25519 scalar basepoint)
        (c.sign (c.sha256 (sshString t.clientLine ++ sshString t.serverLine ++
          sshString t.clientKexInit ++
          sshString ((t.serverKexInit.map serverKexInitBytes).getD []) ++
          sshString c.hostKey ++ sshString clientKey ++ sshString (c.x25519 scalar basepoint) ++
          mpintUnsigned (c.x25519 scalar clientKey)))) := rfl

/- RFC 4253 section 7.2: the keys an exchange derives use K, H and the
   session identifier, which is the first exchange's H. -/
theorem exchange_derives (c : Config) (t : Transport) (clientKey scalar : List UInt8) :
    let h := exchangeHash c t clientKey scalar
    (afterExchange c t clientKey scalar).next =
      some (deriveKeys c.sha256 (mpintUnsigned (sharedSecret c scalar clientKey)) h
        (t.session.getD h)) := by
  simp [afterExchange, sessionAfter]

/- RFC 4253 sections 7.2 and 9: no transport transition overwrites an
   existing session identifier, including successful rekey. -/
theorem transport_session_preserved (c : Config) (t u : Transport) (m o)
    (h : TransportStep c t m u o) (session : List UInt8) (hs : t.session = some session) :
    u.session = some session := by
  cases h <;> simp_all [afterExchange, sessionAfter]

/- RFC 4253 section 10: a supported service is accepted and rejection
   terminates the transport with SERVICE_NOT_AVAILABLE. -/
theorem service_response (c : Config) (t u : Transport) (name : String) (o)
    (h : TransportStep c t (.service name) u o) :
    (u.phase = .authentication ∧ o = [.serviceAccept name]) ∨
    (u.phase = .closed ∧ o = [.disconnect .serviceNotAvailable]) := by
  cases h <;> simp_all

/- RFC 4253 section 7.1: every KEXINIT this server sends is its singleton
   offer with a 16-byte cookie and first_kex_packet_follows FALSE. -/
theorem kexinit_is_ours (c : Config) (t u : Transport) (m o) (h : TransportStep c t m u o)
    (k : KexInit) (hk : Output.algorithms k ∈ o) : k.Ours := by
  cases h
  case version => simp_all
  case algorithms => split_ifs at hk <;> simp_all
  case noAlgorithms hf => rcases hf with rfl | rfl <;> simp_all
  case lateEarly hf => rcases hf with rfl | rfl <;> simp_all
  all_goals simp_all [exchangeReply]

/- RFC 4254 sections 5.1 and 5.2. These resource choices describe this
   engine subset, not universal SSH restrictions. Listeners are the
   (address, port) pairs the peer bound with tcpip-forward. Refusals are
   the REQUEST_FAILUREs owed after every pending reply-wanted global
   request: to unknown requests and to requests that found no room.
   AuthRefusals are the USERAUTH_FAILUREs owed after every pending password
   request, to password requests that found no room (RFC 4252 section 5:
   "If the server rejects the authentication request, it MUST respond with
   SSH_MSG_USERAUTH_FAILURE"). -/
structure State where
  config : Config
  transport : Transport
  channels : List Channel
  proposed : List Proposed := []
  asking : List Asking := []
  listeners : List (List UInt8 × Nat) := []
  refusals : Nat := 0
  authRefusals : Nat := 0
  pending : List Pending
  capacity : Nat
  nextChannel : Nat
  nextPending : Nat
  receiveWindow : Nat
  receivePacket : Nat
  now : Nat
  timeout : Nat
  /- RFC 4252 section 4: the time by which authentication must be
     accepted, counted from the start of the connection (the RFC
     recommends 10 minutes). -/
  authTimeout : Nat
  /- RFC 4252 section 4: the failed authentication attempts allowed (the
     RFC recommends 20), and those made so far. -/
  maxFailures : Nat
  failures : Nat := 0

/- RFC 4254 section 5.2: the largest maximum packet size this server may
   advertise (see `Channel.Valid`). -/
def maxReceivePacket : Nat := 32755

/- RFC 4253 sections 4.2, 6.4; RFC 4254 section 5.2. Configuration
   selects bounded storage and a receive packet size, with no live channels.
   The configured packet size is clamped to what RFC 4254 section 5.2
   allows this server to advertise. -/
def initialState (config : Config) (capacity window packet timeout authTimeout maxFailures : Nat) : State :=
  {
    config,
    transport := initialTransport,
    channels := [],
    pending := [],
    capacity,
    nextChannel := 0,
    nextPending := 0,
    receiveWindow := min window 4096,
    receivePacket := max 1 (min packet maxReceivePacket),
    now := 0,
    timeout,
    authTimeout,
    maxFailures }

/- RFC 4254 sections 5.1 and 5.2: active names are unique and bounded;
   RFC 4253 sections 7.3 and 10: connection service follows key installation.
   Pending names increase in arrival order, so list order is request order
   (sections 4 and 5.4). A pending channel request names a channel this
   side has not closed, since its CLOSE flushes the replies. The monotone
   name supply is engine policy, stricter than permitted reuse. -/
def Invariant (s : State) : Prop :=
  s.channels.length + s.proposed.length + s.asking.length ≤ s.capacity ∧
  s.pending.length ≤ s.capacity ∧ s.listeners.length ≤ s.capacity ∧
  pendingBytes s.pending ≤ 35016 ∧
  s.channels.Pairwise (fun a b => a.localId ≠ b.localId ∧
    (a.Terminal ∨ b.Terminal ∨ a.peer ≠ b.peer)) ∧
  s.pending.Pairwise (fun a b => a.id < b.id) ∧
  (∀ c ∈ s.channels, c.Valid ∧ c.localId < s.nextChannel) ∧
  (∀ q ∈ s.pending, q.id < s.nextPending) ∧
  (∀ q ∈ s.pending, ∀ id r, q.question = .request id r →
    ∃ c ∈ s.channels, c.localId = id ∧ c.sentClose = false) ∧
  0 < s.receivePacket ∧ s.receivePacket ≤ maxReceivePacket ∧ s.receiveWindow ≤ 4096 ∧
  s.transport.receiveSequence < modulus ∧ s.transport.sendSequence < modulus ∧
  (s.transport.phase = .connection → s.transport.sentNewKeys = true ∧
    s.transport.receivedNewKeys = true)

/- RFC 4253 sections 4.2, 6.4; RFC 4254 section 5.1. The initial
   specification has an invariant-satisfying inhabitant for every
   configuration, including a configured packet size of zero or above the
   advertisable maximum. -/
theorem initial_invariant (config : Config) (capacity window packet timeout authTimeout maxFailures : Nat) :
    Invariant (initialState config capacity window packet timeout authTimeout maxFailures) := by
  simp [Invariant, initialState, initialTransport, pendingBytes, modulus, maxReceivePacket]

/- RFC 4254 sections 5.1, 5.3: remove only after the close handshake;
   local abort notifications do not authorize premature number reuse. -/
def replaceChannel (channels : List Channel) (c : Channel) : List Channel :=
  channels.map (fun old => if old.localId = c.localId then c else old)

/- RFC 4253 sections 6.4, 7.3: the receive count advances only for received
   binary packets, send count once per output; keys are selected before send. -/
def account (before after : Transport) (received : Bool) (outputs : List Output) : Transport :=
  { after with
    receiveSequence := if received then advance before.receiveSequence else before.receiveSequence,
    sendSequence := (before.sendSequence + outputs.length) % modulus }

/- RFC 4253 section 11.1: errors and disconnect cancel all live work. -/
def terminated (s : State) : State :=
  { s with
    transport := { s.transport with phase := .closed },
    channels := [],
    proposed := [],
    asking := [],
    refusals := 0,
    authRefusals := 0,
    pending := [] }

/- RFC 4254 section 5.4: an unanswered decision past its deadline. -/
def Pending.lapsed (q : Pending) (now : Nat) : Bool :=
  q.answer.isNone && decide (q.deadline ≤ now)

/- RFC 4254 sections 4, 5.1, 5.4 and 7. Engine policy: a decision the
   application does not make in time is a refusal. The refusal is then sent
   in its turn like any other answer (REQUEST_FAILURE, OPEN_FAILURE or
   CHANNEL_FAILURE); nothing is closed and no reply is dropped. -/
def refuseLapsed (now : Nat) (q : Pending) : Pending :=
  if q.question ≠ .password && q.lapsed now then { q with reported := true, answer := some false }
  else q

/- RFC 4252 section 5.1: authentication is complete once USERAUTH_SUCCESS
   has gone out; the connection service then runs, or resumes after a
   re-exchange (RFC 4253 section 9). -/
def Transport.authenticated (t : Transport) : Bool :=
  t.phase == .connection || t.resume == .connection

/- RFC 4252 section 4: "The server SHOULD have a timeout for
   authentication and disconnect if the authentication has not been
   accepted within the timeout period." Engine policy, inside that rule:
   before authentication is accepted, an undecided password past its own
   deadline also ends the connection. Once it is accepted, no timeout
   applies. -/
def authExpired (s : State) (now : Nat) : Bool :=
  !s.transport.authenticated &&
    (decide (s.authTimeout ≤ now) || s.pending.any (fun q => q.question == .password && q.lapsed now))

/- RFC 4252 section 4: the timeout applies only while authentication has
   not been accepted. -/
theorem authenticated_no_timeout (s : State) (now : Nat) (h : s.transport.authenticated = true) :
    authExpired s now = false := by
  simp [authExpired, h]

/- RFC 4253 section 11.1; RFC 4254 section 5.4: a timer refuses every
   lapsed decision in one tick; an authentication timeout ends the
   transport. A tick sends nothing itself (closing without DISCONNECT is
   allowed, see `Farewell`). -/
def tickState (s : State) (now : Nat) : State :=
  if authExpired s now then terminated { s with now } else
  { s with now, pending := s.pending.map (refuseLapsed now) }

/- RFC 4254 section 5.2: the subset's two bounded channel byte queues;
   initial peer window may still be any uint32, including zero and maximum. -/
def openedChannel (s : State) (peer window packet : Nat) : Channel :=
  {
    localId := s.nextChannel,
    peer,
    send := window,
    receive := s.receiveWindow,
    packet,
    receivePacket := s.receivePacket,
    session := true }

/- RFC 4254 section 5.1: a channel number counts against the capacity
   from the open until the close handshake, whichever side opened it. -/
def State.used (s : State) : Nat := s.channels.length + s.proposed.length + s.asking.length

/- RFC 4254 section 5.1: a peer number names one channel at a time.
   Section 5.3: "The channel is considered closed for a party when it has
   both sent and received SSH_MSG_CHANNEL_CLOSE, and the party may then
   reuse the channel number." A channel whose CLOSE has gone both ways
   (`Channel.Terminal`, which a refused open also reaches) no longer holds
   the peer's number, even while this side still holds the channel to
   hand the application its last data. Such a channel sends nothing more. -/
def State.peerFree (s : State) (peer : Nat) : Prop :=
  (∀ c ∈ s.channels, ¬c.Terminal → c.peer ≠ peer) ∧ ∀ p ∈ s.proposed, p.peer ≠ peer

/- RFC 4254 sections 4, 5.1 and 5.4; RFC 4252 section 5. Engine policy: a
   request that needs the application's decision finds no room when the
   pending table or the 35016-byte payload arena is full, when the payload
   is larger than the 32768 bytes RFC 4253 section 6.1 obliges a receiver
   to take, when names or deadlines would leave 64 bits, or when decisions
   are configured with no time (timeout zero). Such a request is refused
   with the reply its RFC section names, never dropped: the accepting rules
   (`Step.password`, `Step.request`, `Step.globalRequest`,
   `Step.openRequest`) require exactly the negation. -/
def State.noRoom (s : State) (bytes : Nat) : Prop :=
  s.capacity ≤ s.pending.length ∨ s.timeout = 0 ∨ 32768 < bytes ∨
    35016 < pendingBytes s.pending + bytes ∨ 2 ^ 64 ≤ s.nextPending + 1 ∨
    2 ^ 64 ≤ s.now + s.timeout

/- RFC 4254 sections 5.1 and 7.2: the peer may open sessions and
   direct-tcpip channels. Other known types are refused as prohibited;
   unknown types as unknown; an acceptable type without room as a shortage. -/
def OpenKind.acceptable : OpenKind → Bool
  | .session | .direct .. => true
  | _ => false

def openRefusal : OpenKind → Nat
  | .session | .direct .. => 4
  | .other => 3
  | _ => 1

/- RFC 4254 sections 6.3.2 and 7.2: forwarded-tcpip is opened only for a
   listener the peer bound, and x11 only while an open session has an
   X11 grant. -/
def State.mayOpen (s : State) : OpenKind → Bool
  | .forwarded a p _ _ => decide ((a, p) ∈ s.listeners)
  | .x11 _ _ => s.channels.any (fun c => c.session && c.x11 != .off && !c.sentClose)
  | _ => false

/- RFC 4254 section 7.1: the engine keeps bind addresses up to 255 bytes,
   and TCP ports are 16 bits; a longer address, a larger port, or any other
   global name is refused without a decision. -/
def Global.known : Global → Bool
  | .tcpipForward a p | .cancelForward a p => decide (a.length ≤ 255 ∧ p < 65536)
  | .other => false

/- RFC 4254 section 7.1: the lowest unprivileged port, the least a port-0
   bind may report. -/
def unprivileged : Nat := 1024

/- RFC 4254 section 7.1: the listener table after an answered request, or
   none when the request fails. Port 0 binds the unprivileged port the
   application reports; a listener is bound once, and only a bound one is
   cancelled. -/
def forwardResult (listeners : List (List UInt8 × Nat)) (capacity : Nat) (g : Global)
    (accepted : Bool) (bound : Nat) : Option (List (List UInt8 × Nat)) :=
  if accepted then
    match g with
    | .tcpipForward a p =>
      if (p = 0 → unprivileged ≤ bound) ∧
          (if p = 0 then bound else p) < 65536 ∧ a.length ≤ 255 ∧ listeners.length < capacity ∧
          (a, if p = 0 then bound else p) ∉ listeners
      then some (listeners ++ [(a, if p = 0 then bound else p)]) else none
    | .cancelForward a p =>
      if (a, p) ∈ listeners then some (listeners.filter (fun l => l ≠ (a, p))) else none
    | .other => none
  else none

/- RFC 4254 section 7.1: the success reply carries the bound port only
   when the request asked for port 0. -/
def boundPort : Global → Nat → Option Nat
  | .tcpipForward _ 0, bound => some bound
  | _, _ => none

def globalOutput (s : State) (g : Global) (accepted : Bool) (bound : Nat) : Output :=
  match forwardResult s.listeners s.capacity g accepted bound with
  | some _ => .globalReply true (boundPort g bound)
  | none => .globalReply false none

/- RFC 4254 section 7.1: the application learns when a request it accepted
   could not be applied and the peer was refused. -/
def globalNotice (s : State) (id : Nat) (g : Global) (accepted : Bool) (bound : Nat) :
    List Delivery :=
  if accepted && (forwardResult s.listeners s.capacity g accepted bound).isNone
  then [.globalRefused id] else []

/- RFC 4253 sections 4.2 and 11.1: what the application's disconnect sends:
   DISCONNECT with SSH_DISCONNECT_BY_APPLICATION once this server's
   identification line is out, nothing before. -/
def goodbye (t : Transport) : List Output :=
  if t.sentIdentification then [.disconnect .byApplication] else []

/- RFC 4253 sections 6.4, 7.1, 7.3, 10 and 11.1; RFC 4254 sections 4, 5, 6.
   The protocol steps on decoded inputs. A missing step is not permission
   for an unsafe one: `Next` ends the connection only on inputs with no step
   here. Outputs are emitted atomically; byte-level partial writes refine
   them. Application authentication success is only available through a
   queued answer. -/
inductive Step : State → Input → State → List Emission → List Delivery → Prop where
  /- RFC 4253 section 4.2: "both sides MUST send an identification string";
     ours is sendable. -/
  | identification (s v) (hp : s.transport.phase = .version)
      (hs : s.transport.sentIdentification = false) (hv : v.Sendable) :
      Step s (.identification v)
        { s with transport := { s.transport with sentIdentification := true, serverLine := v.line } }
        [emit s.transport (.identification v)] []
  | transport (s t m outputs) (h : TransportStep s.config s.transport m t outputs)
      (hp : ∀ v l, m ≠ .version v l) :
      Step s (.transport m)
        (if t.phase = .closed then terminated { s with transport := account s.transport t true outputs }
         else { s with transport := account s.transport t true outputs })
        (emissions s.transport outputs)
        (if t.phase = .closed then [.disconnected] else [])
  | version (s v line t outputs) (h : TransportStep s.config s.transport (.version v line) t outputs) :
      Step s (.transport (.version v line))
        { s with transport := account s.transport t false outputs }
        (emissions s.transport outputs) []
  /- RFC 4253 section 7.3: "When this message is received, the new keys and
     algorithms MUST be used for receiving." Here this server's NEWKEYS has
     already gone out (`sendKeys`). -/
  | receiveKeys (s) (hp : s.transport.phase = .newKeys)
      (hr : s.transport.receivedNewKeys = false) (hs : s.transport.sentNewKeys = true) :
      Step s (.transport .newKeys) { s with
        transport := account s.transport { s.transport with
          receivedNewKeys := true,
          incoming := s.transport.epoch,
          incomingKeys := s.transport.next.map KeySet.receive,
          phase := resumeAfterKeys { s.transport with receivedNewKeys := true } } true [] } [] []
  /- RFC 4253 section 7.3: NEWKEYS is sent under the old keys, and "All
     messages sent after this message MUST use the new keys and algorithms." -/
  | sendKeys (s) (hp : s.transport.phase = .newKeys) (hs : s.transport.sentNewKeys = false) :
      Step s .sendKeys { s with
        transport := account s.transport { s.transport with
          sentNewKeys := true,
          outgoing := s.transport.epoch,
          outgoingKeys := s.transport.next.map KeySet.send,
          phase := resumeAfterKeys { s.transport with sentNewKeys := true } } false [.newKeys] }
        [emit s.transport .newKeys] []
  /- RFC 4253 sections 7.1, 7.3 and 9: the peer may send higher layer
     messages as soon as it has sent its NEWKEYS ("More application data
     may be sent after the SSH_MSG_NEWKEYS packet has been sent"). So when
     the peer's NEWKEYS arrives before this server has sent its own, this
     server sends its NEWKEYS in the same step, under the old keys, and both
     directions switch: the next packet from the peer finds the higher
     service running. -/
  | receiveSendKeys (s) (hp : s.transport.phase = .newKeys)
      (hr : s.transport.receivedNewKeys = false) (hs : s.transport.sentNewKeys = false) :
      Step s (.transport .newKeys) { s with
        transport := account s.transport { s.transport with
          receivedNewKeys := true,
          sentNewKeys := true,
          incoming := s.transport.epoch,
          outgoing := s.transport.epoch,
          incomingKeys := s.transport.next.map KeySet.receive,
          outgoingKeys := s.transport.next.map KeySet.send,
          phase := s.transport.resume } true [.newKeys] }
        [emit s.transport .newKeys] []
  | password (s bytes supported) (hp : s.transport.phase = .authentication)
      (hc : s.pending.length < s.capacity) (ht : 0 < s.timeout)
      (hb : bytes ≤ 32768 ∧ pendingBytes s.pending + bytes ≤ 35016)
      (hn : s.nextPending + 1 < 2 ^ 64) (hd : s.now + s.timeout < 2 ^ 64) :
      Step s (.password bytes supported) { s with
        transport := account s.transport s.transport true [],
        nextPending := s.nextPending + 1,
        authRefusals := 0,
        pending := s.pending ++ [{
          id := s.nextPending,
          question := .password,
          wantReply := true,
          reported := !supported,
          answer := if supported then none else some false,
          before := s.authRefusals,
          deadline := s.now + s.timeout,
          bytes }] } [] []
  /- RFC 4252 section 5: the client "MAY send several authentication
     requests without waiting for responses from previous requests", and
     "If the server rejects the authentication request, it MUST respond
     with SSH_MSG_USERAUTH_FAILURE". Engine policy: a request that finds no
     room for a decision (the pending table or the payload arena is full,
     or decisions are configured with no time at all) is rejected. Its
     USERAUTH_FAILURE is owed after the replies to the password requests
     ahead of it (`authRefusals`, `Step.refuseAuthFirst`). -/
  | passwordRefused (s bytes supported) (hp : s.transport.phase = .authentication)
      (hfull : s.noRoom bytes) :
      Step s (.password bytes supported) { s with
        transport := account s.transport s.transport true [],
        authRefusals := s.authRefusals + 1 } [] []
  | reported (s q) (hp : s.transport.phase ≠ .closed) (hq : q ∈ s.pending)
      (hr : q.reported = false) :
      Step s (.reported q.id) { s with pending := s.pending.map (fun old => if old.id = q.id then { old with reported := true } else old) } []
        [q.delivery]
  | decision (s q kind accepted port) (hp : s.transport.phase ≠ .closed) (hq : q ∈ s.pending)
      (hr : q.reported = true) (ha : q.answer = none) (ht : s.now < q.deadline)
      (ho : q.question.decision = kind) :
      Step s (.decision kind q.id accepted port) { s with
        pending := s.pending.map (fun old => if old.id = q.id then
          { old with answer := some accepted, bound := port } else old) } [] []
  | staleDecision (s kind id accepted port) (hp : s.transport.phase ≠ .closed)
      (h : ∀ q ∈ s.pending, q.id = id →
        q.question.decision ≠ kind ∨ q.reported = false ∨ q.answer ≠ none ∨ q.deadline ≤ s.now) :
      Step s (.decision kind id accepted port) s [] []
  /- RFC 4252 sections 4 and 5.1: an answer goes out as USERAUTH_SUCCESS
     or USERAUTH_FAILURE; each failure counts against the attempt limit.
     Section 5: the client "MAY send several authentication requests
     without waiting for responses", and the server processes them in
     order. Section 5.1: "When SSH_MSG_USERAUTH_SUCCESS has been sent, any
     further authentication requests received after that SHOULD be
     silently ignored", so a success drops every other pending password and
     every owed refusal. The refusals owed ahead of this request leave
     first (hb). -/
  | passwordAnswer (s q accepted) (hp : s.transport.phase = .authentication)
      (hq : FirstPending q s.pending) (ho : q.question = .password)
      (hr : q.reported = true) (ha : q.answer = some accepted) (hb : q.before = 0)
      (hl : accepted = true ∨ s.failures < s.maxFailures) :
      Step s (.answer q.id) { s with
        transport := account s.transport { s.transport with phase := if accepted then .connection else .authentication } false [.authentication accepted],
        failures := if accepted then s.failures else s.failures + 1,
        authRefusals := if accepted then 0 else s.authRefusals,
        pending := s.pending.filter (fun old =>
          old.id ≠ q.id && !(accepted && old.question == .password)) }
        [emit s.transport (.authentication accepted)] []
  /- RFC 4252 section 4: the implementation "SHOULD limit the number of
     failed authentication attempts a client may perform in a single
     session ... If the threshold is exceeded, the server SHOULD
     disconnect." A failure past the limit ends the connection; RFC 4253
     section 11.1 names the reason NO_MORE_AUTH_METHODS_AVAILABLE. -/
  | passwordLimit (s q outputs) (hp : s.transport.phase = .authentication)
      (hq : FirstPending q s.pending) (ho : q.question = .password)
      (hr : q.reported = true) (ha : q.answer = some false) (hb : q.before = 0)
      (hl : s.maxFailures ≤ s.failures) (hf : Farewell .noMoreAuthMethodsAvailable outputs) :
      Step s (.answer q.id)
        (terminated { s with transport := account s.transport s.transport false outputs })
        (emissions s.transport outputs) [.failed .noMoreAuthMethodsAvailable]
  /- RFC 4252 section 5: a USERAUTH_FAILURE owed to a rejected request
     ahead of the first pending password request, in arrival order; it
     counts against the attempt limit (section 4). -/
  | refuseAuthFirst (s q) (hp : s.transport.phase = .authentication)
      (hq : FirstPending q s.pending) (ho : q.question = .password) (hb : 0 < q.before)
      (hl : s.failures < s.maxFailures) :
      Step s .refuse { s with
        transport := account s.transport s.transport false [.authentication false],
        failures := s.failures + 1,
        pending := s.pending.map (fun old =>
          if old.id = q.id then { old with before := old.before - 1 } else old) }
        [emit s.transport (.authentication false)] []
  /- RFC 4252 section 5: a USERAUTH_FAILURE owed after every pending
     password request. -/
  | refuseAuthTrailing (s) (hp : s.transport.phase = .authentication)
      (hnone : ∀ q ∈ s.pending, q.question ≠ .password) (hr : 0 < s.authRefusals)
      (hl : s.failures < s.maxFailures) :
      Step s .refuse { s with
        transport := account s.transport s.transport false [.authentication false],
        failures := s.failures + 1,
        authRefusals := s.authRefusals - 1 }
        [emit s.transport (.authentication false)] []
  /- RFC 4252 section 4: an owed failure past the attempt limit ends the
     connection, as `passwordLimit` does. -/
  | refuseAuthLimit (s outputs) (hp : s.transport.phase = .authentication)
      (howed : (∃ q, FirstPending q s.pending ∧ q.question = .password ∧ 0 < q.before) ∨
        ((∀ q ∈ s.pending, q.question ≠ .password) ∧ 0 < s.authRefusals))
      (hl : s.maxFailures ≤ s.failures) (hf : Farewell .noMoreAuthMethodsAvailable outputs) :
      Step s .refuse
        (terminated { s with transport := account s.transport s.transport false outputs })
        (emissions s.transport outputs) [.failed .noMoreAuthMethodsAvailable]
  /- RFC 4252 section 5.1: "When SSH_MSG_USERAUTH_SUCCESS has been sent, any
     further authentication requests received after that SHOULD be
     silently ignored." -/
  | passwordIgnored (s bytes supported) (hc : s.transport.phase ≠ .closed)
      (ha : s.transport.authenticated = true) :
      Step s (.password bytes supported)
        { s with transport := account s.transport s.transport true [] } [] []
  /- RFC 4254 section 5.1: a session open. The peer's maximum packet size
     may be any uint32, zero included. -/
  | «open» (s peer window packet bytes) (hp : s.transport.phase = .connection)
      (hc : s.used < s.capacity) (hn : s.nextChannel < modulus)
      (hw : window < modulus) (hpeer : peer < modulus) (hpacket : packet < modulus)
      (hu : s.peerFree peer) :
      Step s (.«open» .session peer window packet bytes) { s with
        transport := account s.transport s.transport true [],
        channels := s.channels ++ [openedChannel s peer window packet],
        nextChannel := s.nextChannel + 1 }
        [] []
  | openRequest (s host port originator originatorPort peer window packet bytes)
      (hp : s.transport.phase = .connection)
      (hc : s.used < s.capacity) (hn : s.nextChannel < modulus)
      (hw : window < modulus) (hpeer : peer < modulus) (hpacket : packet < modulus)
      (hu : s.peerFree peer)
      (hcap : s.pending.length < s.capacity) (ht : 0 < s.timeout)
      (hb : bytes ≤ 32768 ∧ pendingBytes s.pending + bytes ≤ 35016)
      (hnp : s.nextPending + 1 < 2 ^ 64) (hd : s.now + s.timeout < 2 ^ 64) :
      Step s (.«open» (.direct host port originator originatorPort) peer window packet bytes) { s with
        transport := account s.transport s.transport true [],
        proposed := s.proposed ++ [{ localId := s.nextChannel, peer, window, packet }],
        nextChannel := s.nextChannel + 1,
        nextPending := s.nextPending + 1,
        pending := s.pending ++ [{
          id := s.nextPending,
          question := .open s.nextChannel (.direct host port originator originatorPort),
          wantReply := true,
          deadline := s.now + s.timeout,
          bytes }] }
        [] []
  /- RFC 4254 section 5.1: refusals with SSH_OPEN_ADMINISTRATIVELY_PROHIBITED
     (1), SSH_OPEN_UNKNOWN_CHANNEL_TYPE (3) or SSH_OPEN_RESOURCE_SHORTAGE (4). -/
  | rejectOpen (s kind peer window packet bytes)
      (hp : s.transport.phase = .connection)
      (hr : kind.acceptable = false ∨ s.capacity ≤ s.used ∨ modulus ≤ s.nextChannel ∨
        (kind ≠ .session ∧ s.noRoom bytes)) :
      Step s (.«open» kind peer window packet bytes) { s with transport := account s.transport s.transport true [.openFailure peer (openRefusal kind)] }
        [emit s.transport (.openFailure peer (openRefusal kind))] []
  | openAnswer (s p q kind accepted) (hp : s.transport.phase = .connection)
      (hpm : p ∈ s.proposed) (hq : FirstPending q s.pending)
      (hk : q.question = .open p.localId kind) (hr : q.reported = true)
      (ha : q.answer = some accepted) :
      Step s (.answer q.id) { s with
        transport := account s.transport s.transport false
          (if accepted then [] else [.openFailure p.peer 1]),
        proposed := s.proposed.filter (fun old => old.localId ≠ p.localId),
        channels := if accepted then s.channels ++ [{
          localId := p.localId,
          peer := p.peer,
          send := p.window,
          receive := s.receiveWindow,
          packet := p.packet,
          receivePacket := s.receivePacket }] else s.channels,
        pending := s.pending.filter (fun old => old.id ≠ q.id) }
        (if accepted then [] else [emit s.transport (.openFailure p.peer 1)]) []
  | localOpen (s token kind) (hp : s.transport.phase = .connection)
      (hm : s.mayOpen kind = true) (hk : ∀ o op, kind ≠ .x11 o op)
      (hc : s.used < s.capacity) (hn : s.nextChannel < modulus) :
      Step s (.localOpen token kind) { s with
        asking := s.asking ++ [{ localId := s.nextChannel, token, kind }],
        nextChannel := s.nextChannel + 1 } [] []
  | localX11 (s token originator port g) (hp : s.transport.phase = .connection)
      (hg : g ∈ s.channels) (hs : g.session = true) (hx : g.x11 ≠ .off)
      (hclose : g.sentClose = false)
      (hc : s.used < s.capacity) (hn : s.nextChannel < modulus) :
      Step s (.localOpen token (.x11 originator port)) { s with
        channels := replaceChannel s.channels
          { g with x11 := if g.x11 = .single then .off else g.x11 },
        asking := s.asking ++ [{ localId := s.nextChannel, token, kind := .x11 originator port }],
        nextChannel := s.nextChannel + 1 } [] []
  | localRefused (s token kind) (hp : s.transport.phase ≠ .closed) :
      Step s (.localOpen token kind) s []
        [.refused token (if s.transport.phase = .connection ∧ s.mayOpen kind = true then 4 else 1)]
  | openSent (s a) (hp : s.transport.phase = .connection) (ha : a ∈ s.asking)
      (hs : a.sent = false) :
      Step s (.openSent a.localId) { s with
        transport := account s.transport s.transport false
          [.channelOpen a.localId s.receiveWindow s.receivePacket a.kind],
        asking := s.asking.map (fun old =>
          if old.localId = a.localId then { old with sent := true } else old) }
        [emit s.transport (.channelOpen a.localId s.receiveWindow s.receivePacket a.kind)] []
  | openConfirmed (s a peer window packet) (hp : s.transport.phase = .connection)
      (ha : a ∈ s.asking) (hs : a.sent = true)
      (hw : window < modulus) (hpeer : peer < modulus) (hpacket : packet < modulus)
      (hu : s.peerFree peer) :
      Step s (.openConfirmed a.localId peer window packet) { s with
        transport := account s.transport s.transport true [],
        asking := s.asking.filter (fun old => old.localId ≠ a.localId),
        channels := s.channels ++ [{
          localId := a.localId,
          peer,
          send := window,
          receive := s.receiveWindow,
          packet,
          receivePacket := s.receivePacket,
          confirmed := true }] }
        [] [.confirmed a.token a.localId]
  | openFailed (s a reason) (hp : s.transport.phase = .connection)
      (ha : a ∈ s.asking) (hs : a.sent = true) :
      Step s (.openFailed a.localId reason) { s with
        transport := account s.transport s.transport true [],
        asking := s.asking.filter (fun old => old.localId ≠ a.localId) }
        [] [.refused a.token reason]
  /- RFC 4254 sections 5.3 and 5.4: a step that makes this side's CLOSE
     go out first sends FAILURE for every pending reply-wanted request on the
     channel, in order (`flushReplies`). -/
  | channel (s c d m outputs deliveries received)
      (hp : s.transport.phase = .connection) (hc : c ∈ s.channels)
      (h : ChannelStep c m d outputs deliveries)
      (hr : received = (match m with | .adjust _ | .data _ _ | .eof | .close => true | _ => false)) :
      Step s (.channel c.localId m) { s with
        transport := account s.transport s.transport received
          ((if d.sentClose && !c.sentClose then flushReplies s.pending c else []) ++ outputs),
        channels := replaceChannel s.channels d,
        pending := if d.sentClose then s.pending.filter (fun q => q.owner ≠ .channel c.localId) else s.pending }
        (emissions s.transport
          ((if d.sentClose && !c.sentClose then flushReplies s.pending c else []) ++ outputs))
        deliveries
  /- Engine policy: a write the channel cannot take aborts the channel. -/
  | badWrite (s c bytes kind d outputs deliveries)
      (hp : s.transport.phase = .connection) (hc : c ∈ s.channels)
      (hclose : c.sentClose = false)
      (hbad : c.credit < bytes ∨ c.sentEof = true ∨ c.exited = true ∨ ∃ code ∈ kind, modulus ≤ code)
      (hr : ChannelStep c .reset d outputs deliveries) :
      Step s (.channel c.localId (.send bytes kind)) { s with
        transport := account s.transport s.transport false (flushReplies s.pending c ++ outputs),
        channels := replaceChannel s.channels d,
        pending := s.pending.filter (fun q => q.owner ≠ .channel c.localId) }
        (emissions s.transport (flushReplies s.pending c ++ outputs)) deliveries
  /- Engine policy: an exit the RFC does not allow aborts the channel. -/
  | badExit (s c e d outputs deliveries)
      (hp : s.transport.phase = .connection) (hc : c ∈ s.channels) (hs : c.session = true)
      (hclose : c.sentClose = false) (hx : c.exited = false) (hbad : ¬e.Valid)
      (hr : ChannelStep c .reset d outputs deliveries) :
      Step s (.channel c.localId (.exit e)) { s with
        transport := account s.transport s.transport false (flushReplies s.pending c ++ outputs),
        channels := replaceChannel s.channels d,
        pending := s.pending.filter (fun q => q.owner ≠ .channel c.localId) }
        (emissions s.transport (flushReplies s.pending c ++ outputs)) deliveries
  /- RFC 4254 section 5.2: data past the receive window is a peer error.
     "Both parties MAY ignore all extra data" (`ChannelStep.dataExcess`);
     ending the connection is the other permitted answer. -/
  | windowExceeded (s c bytes kind outputs)
      (hp : s.transport.phase = .connection) (hc : c ∈ s.channels)
      (hclose : c.sentClose = false) (he : c.receivedEof = false)
      (hw : c.receive < bytes) (hf : Farewell .protocolError outputs) :
      Step s (.channel c.localId (.data bytes kind))
        (terminated { s with transport := account s.transport s.transport true outputs })
        (emissions s.transport outputs) [.failed .protocolError]
  /- RFC 4254 section 5.4: "If the request is not recognized or is not
     supported for the channel, SSH_MSG_CHANNEL_FAILURE is returned." Engine
     policy: a request that finds no room is not supported; with no earlier
     request of the channel pending, FAILURE goes back at once. -/
  | requestRefused (s c request reply bytes) (hp : s.transport.phase = .connection)
      (hc : c ∈ s.channels) (hclose : c.sentClose = false)
      (hlimit : s.noRoom bytes)
      (hnone : ∀ q ∈ s.pending, q.owner ≠ .channel c.localId) :
      Step s (.request c.localId request reply bytes) { s with
        transport := account s.transport s.transport true
          (if reply then [.requestReply c.peer false] else []) }
        (emissions s.transport (if reply then [.requestReply c.peer false] else [])) []
  /- RFC 4254 sections 5.3 and 5.4. Engine policy: with earlier requests of
     the channel pending and no room for this one, every pending reply and
     this one's reply go out as FAILURE in order, then the channel closes. -/
  | requestLimit (s c request reply bytes d outputs deliveries)
      (hp : s.transport.phase = .connection) (hc : c ∈ s.channels)
      (hclose : c.sentClose = false)
      (hlimit : s.noRoom bytes)
      (hsome : ∃ q ∈ s.pending, q.owner = .channel c.localId)
      (hr : ChannelStep c .reset d outputs deliveries) :
      Step s (.request c.localId request reply bytes) { s with
        transport := account s.transport s.transport true
          (flushReplies s.pending c ++ (if reply then [.requestReply c.peer false] else []) ++
            outputs),
        channels := replaceChannel s.channels d,
        pending := s.pending.filter (fun q => q.owner ≠ .channel c.localId) }
        (emissions s.transport
          (flushReplies s.pending c ++ (if reply then [.requestReply c.peer false] else []) ++
            outputs)) deliveries
  /- RFC 4254 sections 5.3 and 5.4: a request that crossed this side's CLOSE
     is legal. The channel is closing, so it is not acted on, and it gets no
     reply: the peer reads our CLOSE before any reply, answers it with its
     own CLOSE, and "may then reuse the channel number" (section 5.3), so a
     CHANNEL_FAILURE sent now could reach a different channel. -/
  | requestAfterClose (s c request reply bytes) (hp : s.transport.phase = .connection)
      (hc : c ∈ s.channels) (hclose : c.sentClose = true) (hrc : c.receivedClose = false) :
      Step s (.request c.localId request reply bytes) { s with
        transport := account s.transport s.transport true [] } [] []
  /- RFC 4254 sections 6.7 and 6.9: notices are sent with want reply FALSE
     (hw); one that asks for a reply is malformed. -/
  | request (s c request reply bytes) (hp : s.transport.phase = .connection)
      (hc : c ∈ s.channels) (hclose : c.sentClose = false)
      (hw : request.notice = true → reply = false)
      (hcap : s.pending.length < s.capacity) (ht : 0 < s.timeout)
      (hb : bytes ≤ 32768 ∧ pendingBytes s.pending + bytes ≤ 35016)
      (hn : s.nextPending + 1 < 2 ^ 64) (hd : s.now + s.timeout < 2 ^ 64) :
      Step s (.request c.localId request reply bytes) { s with
        transport := account s.transport s.transport true [],
        nextPending := s.nextPending + 1,
        pending := s.pending ++ [{
          id := s.nextPending,
          question := .request c.localId request,
          wantReply := reply,
          reported := !c.session ||
            (!request.notice && (request = .unsupported || (request.starts && c.started))),
          answer := if !c.session then some false
            else if request.notice then some true
            else if request = .unsupported ∨ (request.starts = true ∧ c.started = true) then some false
            else none,
          deadline := s.now + s.timeout,
          bytes }] } [] []
  | requestAnswer (s c q request proposed)
      (hp : s.transport.phase = .connection) (hc : c ∈ s.channels) (hclose : c.sentClose = false)
      (hq : FirstPending q s.pending) (ho : q.question = .request c.localId request)
      (hr : q.reported = true) (ha : q.answer = some proposed) :
      Step s (.answer q.id) { s with
        transport := account s.transport s.transport false (if q.wantReply then [.requestReply c.peer (acceptRequest request c.started proposed)] else []),
        channels := replaceChannel s.channels { c with
          started := c.started || (acceptRequest request c.started proposed && request.starts),
          x11 := grantAfter request (acceptRequest request c.started proposed) c.x11 },
        pending := s.pending.filter (fun old => old.id ≠ q.id) }
        (if q.wantReply then [emit s.transport (.requestReply c.peer (acceptRequest request c.started proposed))] else []) []
  | globalRequest (s request reply bytes) (hp : s.transport.phase = .connection)
      (hk : request.known = true)
      (hcap : s.pending.length < s.capacity) (ht : 0 < s.timeout)
      (hb : bytes ≤ 32768 ∧ pendingBytes s.pending + bytes ≤ 35016)
      (hn : s.nextPending + 1 < 2 ^ 64) (hd : s.now + s.timeout < 2 ^ 64) :
      Step s (.globalRequest request reply bytes) { s with
        transport := account s.transport s.transport true [],
        nextPending := s.nextPending + 1,
        refusals := if reply then 0 else s.refusals,
        pending := s.pending ++ [{
          id := s.nextPending,
          question := .global request,
          wantReply := reply,
          before := if reply then s.refusals else 0,
          deadline := s.now + s.timeout,
          bytes }] } [] []
  | globalRefused (s request reply bytes) (hp : s.transport.phase = .connection)
      (hfull : request.known = false ∨ s.noRoom bytes) :
      Step s (.globalRequest request reply bytes) { s with
        transport := account s.transport s.transport true [],
        refusals := if reply then s.refusals + 1 else s.refusals } [] []
  | refuseFirst (s q) (hp : s.transport.phase = .connection) (hq : q ∈ s.pending)
      (hg : q.repliedGlobal = true)
      (hfirst : ∀ old ∈ s.pending, old.repliedGlobal = true → q.id ≤ old.id)
      (hb : 0 < q.before) :
      Step s .refuse { s with
        transport := account s.transport s.transport false [.globalReply false none],
        pending := s.pending.map (fun old =>
          if old.id = q.id then { old with before := old.before - 1 } else old) }
        [emit s.transport (.globalReply false none)] []
  | refuseTrailing (s) (hp : s.transport.phase = .connection)
      (hnone : ∀ q ∈ s.pending, q.repliedGlobal = false) (hr : 0 < s.refusals) :
      Step s .refuse { s with
        transport := account s.transport s.transport false [.globalReply false none],
        refusals := s.refusals - 1 }
        [emit s.transport (.globalReply false none)] []
  | globalAnswer (s q g accepted) (hp : s.transport.phase = .connection)
      (hq : FirstPending q s.pending) (hg : q.question = .global g)
      (hr : q.reported = true) (ha : q.answer = some accepted) (hb : q.before = 0) :
      Step s (.answer q.id) { s with
        transport := account s.transport s.transport false
          (if q.wantReply then [globalOutput s g accepted q.bound] else []),
        listeners := (forwardResult s.listeners s.capacity g accepted q.bound).getD s.listeners,
        pending := s.pending.filter (fun old => old.id ≠ q.id) }
        (if q.wantReply then [emit s.transport (globalOutput s g accepted q.bound)] else [])
        (globalNotice s q.id g accepted q.bound)
  /- The clock. A tick may come in any live phase, key exchange included. -/
  | tick (s now) (hp : s.transport.phase ≠ .closed)
      (ht : s.now ≤ now) (hb : now < 2 ^ 64) :
      Step s (.tick now) (tickState s now) []
        (if authExpired s now then [.timedOut] else [])
  | retire (s c) (hp : s.transport.phase = .connection) (hc : c ∈ s.channels)
      (ht : c.Terminal) (hb : c.buffered = []) :
      Step s (.retire c.localId) { s with
        channels := s.channels.filter (fun old => old.localId ≠ c.localId),
        pending := s.pending.filter (fun q => q.owner ≠ .channel c.localId) }
        [] (if c.reset then [] else [.closed c.localId])
  /- RFC 4253 section 11.1: the application ends the connection with
     SSH_DISCONNECT_BY_APPLICATION; "The sender MUST NOT send or receive any
     data after this message". RFC 4253 section 4.2: before this server's
     identification line has gone out no binary packet may, so the
     connection then closes without one. -/
  | disconnect (s) (hp : s.transport.phase ≠ .closed) :
      Step s .disconnect
        (terminated { s with transport := account s.transport s.transport false (goodbye s.transport) })
        (emissions s.transport (goodbye s.transport)) [.disconnected]

/- RFC 4253 section 11.1: a closed connection takes no protocol step. -/
theorem closed_stuck (s : State) (hp : s.transport.phase = .closed) :
    ¬∃ i t o a, Step s i t o a := by
  rintro ⟨i, t, o, a, h⟩
  cases h <;> try simp_all
  · exact transport_closed_stuck _ _ hp ⟨_, _, _, by assumption⟩
  · exact transport_closed_stuck _ _ hp ⟨_, _, _, by assumption⟩

/- RFC 4253 section 11.1: exactly the closed states are stuck; a live
   connection can always be ended by the application. -/
theorem stuck_iff (s : State) :
    (¬∃ i t o a, Step s i t o a) ↔ s.transport.phase = .closed := by
  constructor
  · intro h
    by_contra hp
    exact h ⟨.disconnect, _, _, _, Step.disconnect s hp⟩
  · exact closed_stuck s

/- RFC 4253 section 4.2: before this server's identification line has gone
   out, ending the connection sends no binary packet. -/
theorem disconnect_before_line (s t : State) (es ds) (h : Step s .disconnect t es ds)
    (hs : s.transport.sentIdentification = false) : es = [] := by
  cases h
  simp [goodbye, emissions, hs]

/- RFC 4252 section 5.1: once authentication succeeded, a further
   USERAUTH_REQUEST is ignored: it changes nothing but the packet count and
   sends nothing. -/
theorem auth_request_ignored (s : State) (bytes : Nat) (supported : Bool)
    (hc : s.transport.phase ≠ .closed) (ha : s.transport.authenticated = true) :
    Step s (.password bytes supported)
      { s with transport := account s.transport s.transport true [] } [] [] :=
  .passwordIgnored s bytes supported hc ha

/- RFC 4252 section 4: a connection still unauthenticated at its
   authentication deadline is ended by the next tick. -/
theorem auth_timeout_ends (s : State) (now : Nat)
    (ha : s.transport.authenticated = false) (ht : s.authTimeout ≤ now) :
    (tickState s now).transport.phase = .closed := by
  simp [tickState, authExpired, ha, ht, terminated]

/- RFC 4252 section 4: a failure past the attempt limit never sends
   another USERAUTH_FAILURE; the connection ends. -/
theorem failure_limit_ends (s t : State) (id : Nat) (es ds) (h : Step s (.answer id) t es ds)
    (hl : s.maxFailures ≤ s.failures)
    (hf : ∃ e ∈ es, e.message = .authentication false) :
    False := by
  cases h with
  | passwordAnswer q accepted hp hq ho hr ha _ hl' =>
    rcases hl' with rfl | hl'
    · simp [emit] at hf
    · omega
  | passwordLimit q outputs hp hq ho hr ha _ hl' hf' =>
    rcases hf' with rfl | rfl <;> simp [emissions, emit] at hf
  | requestAnswer => split at hf <;> simp_all [emit]
  | openAnswer => split at hf <;> simp_all [emit]
  | globalAnswer =>
    split at hf <;> simp_all [emit, globalOutput]
    split at hf <;> simp_all

/- RFC 4253 sections 6.4 and 9: packet counters stay uint32-sized across
   receive, output and rekey; there is no special sequence reset at NEWKEYS. -/
theorem account_bounded (before after : Transport) (received : Bool) (outputs : List Output)
    (h : before.receiveSequence < modulus) :
    (account before after received outputs).receiveSequence < modulus ∧
    (account before after received outputs).sendSequence < modulus := by
  simp only [account]
  constructor
  · split_ifs
    · exact advance_bounded _
    · exact h
  · exact Nat.mod_lt _ (by norm_num [modulus])

/- RFC 4254 section 4: a global request without want-reply produces no
   response packet. -/
theorem global_no_reply (s t : State) (request : Global) (bytes : Nat) (o a)
    (h : Step s (.globalRequest request false bytes) t o a) : o = [] := by
  cases h <;> rfl

/- RFC 4253 sections 7.2 and 7.3: the send transition stamps NEWKEYS with
   the old keys and switches the following outgoing packets to the new
   epoch and to the send keys the exchange derived. -/
theorem send_keys_switch (s t : State) (o a) (h : Step s .sendKeys t o a) :
    o = [emit s.transport .newKeys] ∧ t.transport.outgoing = s.transport.epoch ∧
      t.transport.outgoingKeys = s.transport.next.map KeySet.send := by
  cases h
  simp [account]

/- RFC 4253 sections 7.2 and 7.3: the receive transition switches incoming
   packets to the receive keys the exchange derived. If this server's
   NEWKEYS has gone out, sending stays as it was; otherwise NEWKEYS goes
   out now under the old keys and sending switches too. -/
theorem receive_keys_switch (s t : State) (o a) (h : Step s (.transport .newKeys) t o a) :
    t.transport.incomingKeys = s.transport.next.map KeySet.receive ∧
      (s.transport.sentNewKeys = true →
        t.transport.outgoingKeys = s.transport.outgoingKeys ∧
        t.transport.outgoing = s.transport.outgoing ∧ o = []) ∧
      (s.transport.sentNewKeys = false →
        o = [emit s.transport .newKeys] ∧ t.transport.outgoing = s.transport.epoch ∧
        t.transport.outgoingKeys = s.transport.next.map KeySet.send) := by
  cases h
  case receiveKeys => simp_all [account]
  case receiveSendKeys => simp_all [account]
  case transport => rename_i h _; cases h; simp_all

/- RFC 4253 sections 7.1, 7.3 and 9: the peer's NEWKEYS always resumes the
   higher service, so higher layer messages the peer sends after its
   NEWKEYS have their steps. -/
theorem receive_keys_resumes (s t : State) (o a) (h : Step s (.transport .newKeys) t o a) :
    t.transport.phase = s.transport.resume := by
  cases h
  case receiveKeys => simp_all [account, resumeAfterKeys]
  case receiveSendKeys => simp [account]
  case transport => rename_i h _; cases h; simp_all
/- RFC 4254 section 7.2: a forwarded-tcpip channel is opened toward the
   peer only for a listener the peer bound. -/
theorem local_open_needs_permission (s t : State) (token : Nat) (kind : OpenKind) (o a)
    (h : Step s (.localOpen token kind) t o a) (hn : t.asking ≠ s.asking) :
    s.mayOpen kind = true := by
  cases h
  case localX11 =>
    simp only [State.mayOpen, List.any_eq_true]
    exact ⟨_, ‹_ ∈ s.channels›, by simp_all⟩
  all_goals simp_all

/- RFC 4254 section 7.2: the permission for forwarded-tcpip is a bound
   listener. -/
theorem mayOpen_forwarded (s : State) (a : List UInt8) (p : Nat) (o : List UInt8) (op : Nat) :
    s.mayOpen (.forwarded a p o op) = true ↔ (a, p) ∈ s.listeners := by
  simp [State.mayOpen]

/- RFC 4254 section 6.3.2: the permission for x11 is an open session with
   an X11 grant. -/
theorem mayOpen_x11 (s : State) (o : List UInt8) (op : Nat) :
    s.mayOpen (.x11 o op) = true ↔
      ∃ c ∈ s.channels, c.session = true ∧ c.x11 ≠ .off ∧ c.sentClose = false := by
  simp [State.mayOpen, and_assoc]

/- RFC 4254 section 7.1: a successful reply carries a port only for a
   request for port 0, and then the unprivileged 16-bit port the
   application bound. -/
theorem bound_port_only_for_zero (s : State) (g : Global) (accepted : Bool) (bound n : Nat)
    (h : globalOutput s g accepted bound = .globalReply true (some n)) :
    ∃ a, g = .tcpipForward a 0 ∧ n = bound ∧ unprivileged ≤ bound ∧ bound < 65536 := by
  unfold globalOutput at h
  split at h
  · rename_i l hl
    cases g with
    | tcpipForward a p =>
      cases p with
      | zero =>
        simp only [boundPort, Output.globalReply.injEq, true_and, Option.some.injEq] at h
        simp only [forwardResult] at hl
        split_ifs at hl with hacc hok
        · exact ⟨a, rfl, h.symm, by simpa using hok.1, by simpa using hok.2.1⟩
      | succ k => simp [boundPort] at h
    | cancelForward a p => simp [boundPort] at h
    | other => simp [boundPort] at h
  · simp at h

/- RFC 4254 section 7.1: a failure reply carries no data. -/
theorem refusal_has_no_port (s : State) (g : Global) (accepted : Bool) (bound : Nat)
    (b : Option Nat) (h : globalOutput s g accepted bound = .globalReply false b) : b = none := by
  unfold globalOutput at h
  split at h <;> simp_all

/- RFC 4254 section 7.1: when the peer is refused a request the application
   accepted, the application is told. -/
theorem accepted_refusal_reported (s : State) (id : Nat) (g : Global) (bound : Nat)
    (b : Option Nat) (h : globalOutput s g true bound = .globalReply false b) :
    globalNotice s id g true bound = [.globalRefused id] := by
  unfold globalOutput at h
  split at h
  · simp at h
  · rename_i hl
    simp [globalNotice, hl]

/- RFC 4254 section 7.1: a request the application accepted and the engine
   applied, or one the application refused, tells the application nothing. -/
theorem applied_tells_nothing (s : State) (id : Nat) (g : Global) (accepted : Bool)
    (bound : Nat) (h : globalOutput s g accepted bound = .globalReply true (boundPort g bound) ∨
      accepted = false) :
    globalNotice s id g accepted bound = [] := by
  rcases h with h | h
  · unfold globalOutput at h
    split at h
    · rename_i l hl
      simp [globalNotice, hl]
    · simp at h
  · simp [globalNotice, h]

/- RFC 4254 section 7.1: an accepted bind leaves its listener bound. -/
theorem forward_binds (listeners : List (List UInt8 × Nat)) (capacity : Nat) (a : List UInt8)
    (p : Nat) (accepted : Bool) (bound : Nat) (l : List (List UInt8 × Nat))
    (h : forwardResult listeners capacity (.tcpipForward a p) accepted bound = some l) :
    accepted = true ∧ (a, if p = 0 then bound else p) ∈ l := by
  simp only [forwardResult] at h
  split_ifs at h with hacc hok <;> (simp only [Option.some.injEq] at h; subst h; simp_all)

/- RFC 4254 section 7.1: a successful cancel unbinds the listener. -/
theorem cancel_unbinds (listeners : List (List UInt8 × Nat)) (capacity : Nat) (a : List UInt8)
    (p : Nat) (accepted : Bool) (bound : Nat) (l : List (List UInt8 × Nat))
    (h : forwardResult listeners capacity (.cancelForward a p) accepted bound = some l) :
    (a, p) ∉ l := by
  simp only [forwardResult] at h
  split_ifs at h with hacc hmem
  simp only [Option.some.injEq] at h
  subst h
  simp

/- RFC 4254 section 7.1: every bound listener has a 16-bit TCP port. -/
theorem listener_ports_fit (listeners : List (List UInt8 × Nat)) (capacity : Nat) (g : Global)
    (accepted : Bool) (bound : Nat) (l : List (List UInt8 × Nat))
    (h : forwardResult listeners capacity g accepted bound = some l)
    (hl : ∀ e ∈ listeners, e.2 < 65536) : ∀ e ∈ l, e.2 < 65536 := by
  simp only [forwardResult] at h
  split_ifs at h with hacc
  · cases g with
    | tcpipForward a p =>
      simp only at h
      by_cases hok : (p = 0 → unprivileged ≤ bound) ∧ (if p = 0 then bound else p) < 65536 ∧
          a.length ≤ 255 ∧ listeners.length < capacity ∧
          (a, if p = 0 then bound else p) ∉ listeners
      · rw [ite_eq_left hok, Option.some.injEq] at h
        subst h
        intro e he
        simp only [List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hl e he
        · exact hok.2.1
      · rw [ite_eq_right hok] at h
        simp at h
    | cancelForward a p =>
      simp only at h
      split_ifs at h
      simp only [Option.some.injEq] at h
      subst h
      intro e he
      exact hl e (List.mem_filter.mp he).1
    | other => simp at h

/- RFC 4254 section 4: global replies leave in request order. A step that
   replies to a global request answers the oldest pending global request. -/
theorem global_reply_in_order (s t : State) (id : Nat) (o a)
    (h : Step s (.answer id) t o a)
    (hr : ∀ e ∈ o, ∃ ok b, e.message = .globalReply ok b) (hne : o ≠ []) :
    ∃ q, FirstPending q s.pending ∧ q.id = id ∧ q.owner = .global := by
  cases h with
  | passwordAnswer => simp [emit] at hr
  | passwordLimit =>
    rename_i hf
    rcases hf with rfl | rfl <;> simp_all [emissions, emit]
  | requestAnswer =>
    split at hr <;> simp_all [emit]
  | openAnswer =>
    split at hr <;> simp_all [emit]
  | globalAnswer q g accepted hp hq hg =>
    exact ⟨q, hq, rfl, by simp [Pending.owner, hg, Question.owner]⟩

/- RFC 4254 section 4: the refusals owed to global requests that arrived
   before a reply-wanted one leave before its reply. -/
theorem global_reply_after_owed (s t : State) (id : Nat) (o a)
    (h : Step s (.answer id) t o a)
    (hr : ∀ e ∈ o, ∃ ok b, e.message = .globalReply ok b) (hne : o ≠ []) :
    ∃ q ∈ s.pending, q.id = id ∧ q.before = 0 := by
  cases h with
  | passwordAnswer => simp [emit] at hr
  | passwordLimit =>
    rename_i hf
    rcases hf with rfl | rfl <;> simp_all [emissions, emit]
  | requestAnswer =>
    split at hr <;> simp_all [emit]
  | openAnswer =>
    split at hr <;> simp_all [emit]
  | globalAnswer q g accepted hp hq hg hrep ha hb => exact ⟨q, hq.1, rfl, hb⟩

/- RFC 4254 section 4: a reply-wanted global request that finds no room
   for a decision is refused in its turn; the connection stays up. -/
theorem full_table_refuses (s : State) (g : Global) (bytes : Nat)
    (hp : s.transport.phase = .connection) (hfull : s.capacity ≤ s.pending.length) :
    ∃ t, Step s (.globalRequest g true bytes) t [] [] ∧ t.refusals = s.refusals + 1 ∧
      t.transport.phase = .connection :=
  ⟨_, .globalRefused s g true bytes hp (Or.inr (Or.inl hfull)), rfl, by simp [account, hp]⟩

/- RFC 4252 section 5: during authentication every USERAUTH_REQUEST has a
   step, whatever room is left and whatever timeout is configured; a
   request without room is rejected (`Step.passwordRefused`), never a
   reason to end the connection. -/
theorem password_has_step (s : State) (bytes : Nat) (supported : Bool)
    (hp : s.transport.phase = .authentication) :
    ∃ t es ds, Step s (.password bytes supported) t es ds := by
  by_cases h : s.noRoom bytes
  · exact ⟨_, _, _, .passwordRefused s bytes supported hp h⟩
  · simp only [State.noRoom, not_or] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨_, _, _, .password s bytes supported hp (Nat.lt_of_not_le h1)
      (Nat.pos_of_ne_zero h2) ⟨Nat.le_of_not_lt h3, Nat.le_of_not_lt h4⟩
      (Nat.lt_of_not_le h5) (Nat.lt_of_not_le h6)⟩

/- RFC 4254 section 4: once the connection service runs, every global
   request has a step: it is queued for a decision or refused. -/
theorem global_has_step (s : State) (g : Global) (reply : Bool) (bytes : Nat)
    (hp : s.transport.phase = .connection) :
    ∃ t es ds, Step s (.globalRequest g reply bytes) t es ds := by
  by_cases h : g.known = false ∨ s.noRoom bytes
  · exact ⟨_, _, _, .globalRefused s g reply bytes hp h⟩
  · simp only [State.noRoom, not_or, Bool.not_eq_false] at h
    obtain ⟨hk, h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨_, _, _, .globalRequest s g reply bytes hp hk (Nat.lt_of_not_le h1)
      (Nat.pos_of_ne_zero h2) ⟨Nat.le_of_not_lt h3, Nat.le_of_not_lt h4⟩
      (Nat.lt_of_not_le h5) (Nat.lt_of_not_le h6)⟩

/- RFC 4254 sections 5.1 and 7.2: once the connection service runs, a
   direct-tcpip open naming a free peer number has a step: it is queued
   for a decision or answered with OPEN_FAILURE. -/
theorem direct_open_has_step (s : State) (host originator : List UInt8)
    (port originatorPort peer window packet bytes : Nat)
    (hp : s.transport.phase = .connection) (hu : s.peerFree peer)
    (hw : window < modulus) (hpeer : peer < modulus) (hpacket : packet < modulus) :
    ∃ t es ds,
      Step s (.«open» (.direct host port originator originatorPort) peer window packet bytes)
        t es ds := by
  by_cases h : s.capacity ≤ s.used ∨ modulus ≤ s.nextChannel ∨ s.noRoom bytes
  · refine ⟨_, _, _, .rejectOpen s _ peer window packet bytes hp ?_⟩
    rcases h with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨by simp, h⟩))
  · simp only [State.noRoom, not_or] at h
    obtain ⟨hc, hn, h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨_, _, _, .openRequest s host port originator originatorPort peer window packet bytes hp
      (Nat.lt_of_not_le hc) (Nat.lt_of_not_le hn) hw hpeer hpacket hu (Nat.lt_of_not_le h1)
      (Nat.pos_of_ne_zero h2) ⟨Nat.le_of_not_lt h3, Nat.le_of_not_lt h4⟩
      (Nat.lt_of_not_le h5) (Nat.lt_of_not_le h6)⟩

/- RFC 4254 section 5.3: a CHANNEL_OPEN may reuse the peer number of a
   channel whose CLOSE has gone both ways, even while that channel still
   holds data for the application. -/
theorem closed_number_reusable (s : State) (c : Channel) (ht : c.Terminal)
    (hu : s.peerFree c.peer) :
    { s with channels := s.channels ++ [c] }.peerFree c.peer := by
  refine ⟨fun d hd hnt => ?_, hu.2⟩
  rcases List.mem_append.mp hd with hd | hd
  · exact hu.1 d hd hnt
  · rw [List.mem_singleton] at hd; subst hd; exact absurd ht hnt

/- RFC 4254 section 4: a refusal owed after every pending request leaves
   only once no reply-wanted global request is pending. -/
theorem trailing_refusal_waits (s t : State) (o a) (h : Step s .refuse t o a)
    (hopen : t.transport.phase ≠ .closed)
    (hr : t.refusals < s.refusals) : ∀ q ∈ s.pending, q.repliedGlobal = false := by
  cases h <;> simp_all [terminated]

/- RFC 4254 section 4: a global request that gets no reply holds back no
   refusal. -/
theorem no_reply_holds_back_nothing (s : State) (hp : s.transport.phase = .connection)
    (hnone : ∀ q ∈ s.pending, q.repliedGlobal = false) (hr : 0 < s.refusals) :
    ∃ t, Step s .refuse t [emit s.transport (.globalReply false none)] [] :=
  ⟨_, .refuseTrailing s hp hnone hr⟩

/- RFC 4254 section 7.2: a direct-tcpip open sends nothing to the peer
   before the application decides, unless the engine has no room for it. -/
theorem direct_open_waits (s t : State) (host originator : List UInt8)
    (port originatorPort peer window packet bytes : Nat) (o a)
    (h : Step s (.«open» (.direct host port originator originatorPort) peer window packet bytes)
      t o a) :
    o = [] ∨ o = [emit s.transport (.openFailure peer 4)] := by
  cases h <;> simp_all [openRefusal]

/- RFC 4254 sections 4, 5.1, 5.4 and 7: an unanswered request or open past
   its deadline is refused in its turn, not dropped and not closed. -/
theorem lapsed_refused (now : Nat) (q : Pending) (hr : q.question ≠ .password)
    (hl : q.lapsed now = true) :
    (refuseLapsed now q).answer = some false ∧ (refuseLapsed now q).reported = true := by
  simp [refuseLapsed, hr, hl]

/- RFC 4254 section 5.4: a refused lapsed request keeps its name, owner and
   reply flag, so its CHANNEL_FAILURE still goes out in order. -/
theorem lapsed_keeps_place (now : Nat) (q : Pending) :
    (refuseLapsed now q).id = q.id ∧ (refuseLapsed now q).question = q.question ∧
      (refuseLapsed now q).wantReply = q.wantReply := by
  unfold refuseLapsed
  split_ifs <;> simp


/- RFC 4254 section 6.3.2: an x11 channel is opened only while an open
   session holds an X11 grant; a single-connection grant is then spent. -/
theorem x11_open_spends_grant (s t : State) (token : Nat) (originator : List UInt8) (port : Nat)
    (o a) (h : Step s (.localOpen token (.x11 originator port)) t o a)
    (hn : t.asking ≠ s.asking) :
    ∃ g ∈ s.channels, g.session = true ∧ g.x11 ≠ .off ∧ g.sentClose = false ∧
      t.channels = replaceChannel s.channels
        { g with x11 := if g.x11 = .single then .off else g.x11 } := by
  cases h
  case localX11 => exact ⟨_, ‹_ ∈ s.channels›, ‹_›, ‹_›, ‹_›, rfl⟩
  all_goals simp_all

/- RFC 4254 section 6.3.1: a refused x11-req grants nothing. -/
theorem refused_request_grants_nothing (r : Request) (g : X11Grant) :
    grantAfter r false g = g := by
  cases r <;> rfl

/- RFC 4254 section 6.3.1: only an accepted x11-req changes a grant. -/
theorem only_x11_grants (r : Request) (accepted : Bool) (g : X11Grant)
    (h : grantAfter r accepted g ≠ g) :
    accepted = true ∧ ∃ single protocol cookie screen, r = .x11 single protocol cookie screen := by
  cases r <;> cases accepted <;> simp_all [grantAfter]


/- Engine policy (not RFC 4254 section 6.10): a reported exit leaves
   before the channel's EOF. -/
theorem exit_precedes_eof (c d : Channel) (o a) (h : ChannelStep c .sendEof d o a) :
    c.exit = none := by
  cases h
  assumption

/- RFC 4254 section 6.10: a reported exit leaves before the channel's CLOSE. -/
theorem exit_precedes_close (c d : Channel) (o a) (h : ChannelStep c .sendClose d o a) :
    c.exit = none := by
  cases h
  assumption

/- RFC 4254 section 6.10: the notice carries the reported exit to the
   peer's channel number and makes a CLOSE owed. Engine policy: it follows
   the queued data. -/
theorem exit_after_data (c d : Channel) (o a) (h : ChannelStep c .sendExit d o a) :
    c.queued = 0 ∧ ∃ e, c.exit = some e ∧ o = [.exit c.peer e] ∧ d.exit = none ∧
      d.closeOwed = true := by
  cases h with
  | sendExit e he hq => exact ⟨hq, e, he, rfl, rfl, rfl⟩

/- Engine policy (not RFC 4254 section 6.10): no data is taken once the
   program has ended. -/
theorem no_write_after_exit (c d : Channel) (n : Nat) (kind : Option Nat) (o a)
    (h : ChannelStep c (.send n kind) d o a) : c.exited = false := by
  cases h
  assumption

/- RFC 4254 section 6.10: a channel reports one exit. -/
theorem exit_once (c d : Channel) (e : Exit) (o a) (h : ChannelStep c (.exit e) d o a) :
    c.exited = false ∧ d.exited = true ∧ d.exit = some e := by
  cases h
  simp_all

/- RFC 4254 section 6.10: an ended program stays ended. -/
theorem exited_stays (c d : Channel) (m : ChannelMessage) (o a)
    (h : ChannelStep c m d o a) (hx : c.exited = true) : d.exited = true := by
  cases h <;> simp_all

/- RFC 4254 section 6.10: an exit notice from the peer takes no decision
   and owes no reply; the application is told it as a notice. -/
theorem notice_needs_no_decision (s t : State) (localId : Nat) (r : Request) (reply : Bool)
    (bytes : Nat) (o a) (h : Step s (.request localId r reply bytes) t o a)
    (hn : r.notice = true) (hs : ∀ c ∈ s.channels, c.localId = localId → c.session = true) :
    ∀ q ∈ t.pending, q ∉ s.pending →
      q.answer = some true ∧ q.wantReply = false ∧ q.delivery = .notice localId r := by
  intro q hq hnew
  cases h with
  | request c _ _ _ hp hc =>
    have hsession := hs c hc rfl
    simp_all [Pending.delivery]
  | _ => simp_all

/- RFC 4254 section 6: a request on a channel that is not a session is
   refused without a decision; the reply goes back only when wanted. -/
theorem non_session_request_refused (s t : State) (localId : Nat) (r : Request) (reply : Bool)
    (bytes : Nat) (o a) (h : Step s (.request localId r reply bytes) t o a)
    (hs : ∀ d ∈ s.channels, d.localId = localId → d.session = false) :
    ∀ q ∈ t.pending, q ∉ s.pending → q.answer = some false ∧ q.reported = true := by
  intro q hq hnew
  cases h with
  | request d _ _ _ hp hd =>
    have hsession := hs d hd rfl
    simp_all
  | _ => simp_all [List.mem_filter]

/- RFC 4254 section 6.10: only a session reports an exit. -/
theorem exit_needs_session (c d : Channel) (e : Exit) (o a) (h : ChannelStep c (.exit e) d o a) :
    c.session = true := by
  cases h
  assumption


/- RFC 4254 sections 6.5, 6.3.1, 6.7 and 6.9: removing an answered notice
   neither starts a program nor changes an X11 grant. -/
theorem notice_changes_no_channel (r : Request) (hn : r.notice = true) :
    r.starts = false ∧ ∀ accepted g, grantAfter r accepted g = g := by
  cases r <;> simp_all [Request.notice, Request.starts, grantAfter]


/- RFC 4254 sections 6.7 and 6.9: window-change and signal carry no reply
   flag and take no decision; they are reported as notices. -/
theorem windowChange_signal_are_notices (width height : Axis) (name : String) :
    (Request.windowChange width height).notice = true ∧
      (Request.signal name).notice = true := ⟨rfl, rfl⟩

/- RFC 4254 section 6.10: an exit-signal leaves only with a valid signal
   name, a UTF-8 message, and a language tag. -/
theorem exit_signal_valid (c d : Channel) (name : String) (coreDumped : Bool)
    (message language : List UInt8) (o a)
    (h : ChannelStep c (.exit (.signal name coreDumped message language)) d o a) :
    SignalName name ∧ Utf8 message ∧ LanguageTag language := by
  cases h
  rename_i hv
  exact hv

/- RFC 4254 section 6.10: the name goes without the "SIG" prefix, so
   "SIGTERM" is not a signal name. -/
theorem sigterm_not_a_name : ¬SignalName "SIGTERM" := by
  rintro ⟨-, -, h | ⟨pre, domain, heq, -, -, -, -⟩⟩
  · simp [signalNames] at h
  · have hat : '@' ∈ "SIGTERM".toList := by
      rw [heq]
      simp
    revert hat
    decide

/- RFC 4254 section 6.10: an exit whose fields the RFC does not allow
   closes only its channel. -/
theorem invalid_exit_closes_channel (s t : State) (localId : Nat) (e : Exit) (o a)
    (h : Step s (.channel localId (.exit e)) t o a) (hbad : ¬e.Valid) :
    ∃ c ∈ s.channels, c.localId = localId ∧ ∃ d, d.sentClose = true ∧
      t.channels = replaceChannel s.channels d := by
  cases h with
  | channel c d m outputs deliveries received hp hc hstep =>
    cases hstep
    contradiction
  | badExit c e d outputs deliveries hp hc hs hclose hx hb hr =>
    refine ⟨c, hc, rfl, d, ?_, rfl⟩
    cases hr <;> rfl


/- The machine on the wire. -/

/- RFC 4253 sections 4.2 and 6: what reaches the server. The peer's
   identification line (without CR LF), one binary packet as received, or a
   local command or engine step. -/
inductive Event where
  | line (bytes : List UInt8)
  | packet (wire : List UInt8)
  | command (input : Input)

/- RFC 4253 sections 4.2 and 6: what leaves the server. -/
inductive Wire where
  | line (bytes : List UInt8)
  | packet (epoch sequence : Nat) (keys : Option Keys) (frame : Frame)
  deriving DecidableEq

/- RFC 4253 sections 4.2, 6, 6.1 and 6.4. Our line ends in CR LF. A packet
   carries the encoded payload, padding the sender chooses within the
   section 6 rules, and stays within the section 6.1 limits: "the larger
   packets MAY be sent if the identification string indicates that the
   other party is able to process them", which this server never assumes. -/
def Framed (c : Config) (e : Emission) (w : Wire) : Prop :=
  match e.message with
  | .identification v => w = .line v.wire
  | _ => ∃ f, w = .packet e.epoch (e.sequence.getD 0) e.keys f ∧
      f.payload = c.encode e.message ∧ f.Aligned e.keys.isSome ∧ f.Within e.keys.isSome

/- RFC 4253 section 6: a payload of at most 32768 bytes always has a
   permitted framing. -/
theorem framing_exists (c : Config) (e : Emission)
    (hfit : (c.encode e.message).length ≤ 32768) : ∃ w, Framed c e w := by
  unfold Framed
  split
  · exact ⟨_, rfl⟩
  · set L := (c.encode e.message).length
    by_cases ha : e.keys.isSome = true
    · refine ⟨_, ⟨c.encode e.message, List.replicate (4 + (16 - (5 + L) % 16) % 16) 0⟩, rfl, rfl,
        ?_, ?_⟩
      · simp only [Frame.Aligned, ha, ↓reduceIte, List.length_replicate]
        omega
      · simp only [Frame.Within, ha, ↓reduceIte, List.length_replicate]
        omega
    · have hb : e.keys.isSome = false := by simpa using ha
      refine ⟨_, ⟨c.encode e.message, List.replicate (4 + (8 - (9 + L) % 8) % 8) 0⟩, rfl, rfl,
        ?_, ?_⟩
      · simp only [Frame.Aligned, hb, Bool.false_eq_true, ↓reduceIte, List.length_replicate]
        omega
      · simp only [Frame.Within, hb, Bool.false_eq_true, ↓reduceIte, List.length_replicate]
        omega

/- RFC 4253 sections 6 and 6.4: the frame of received bytes. Before the
   first NEWKEYS from the peer there is no cipher and no MAC; afterwards
   the negotiated cipher opens and checks it. -/
def Transport.frameOf (c : Config) (t : Transport) (wire : List UInt8) : Option Frame :=
  match t.incomingKeys with
  | none => clearFrame wire
  | some k => c.openFrame k t.receiveSequence wire

/- RFC 4253 section 4.2: why an identification line is refused. -/
def lineReason (c : Config) (bytes : List UInt8) : Reason :=
  match c.parseLine bytes with
  | some v => if v.protocol = "2.0" then .protocolError else .protocolVersionNotSupported
  | none => .protocolError

/- RFC 4253 section 11.1: a failed connection, after its farewell. -/
def fail (s : State) (outputs : List Output) : State :=
  terminated { s with transport := account s.transport s.transport true outputs }

/- The server. Each received packet is framed, opened, decoded and handed to
   `Step`; the connection ends on a packet only when the packet fails one of
   those stages or has no protocol step in the current state. Every
   emission leaves in a permitted framing. -/
inductive Next : State → Event → State → List Wire → List Delivery → Prop where
  | line (s v bytes t es ds ws) (hp : s.transport.phase = .version)
      (hv : s.config.parseLine bytes = some v)
      (h : Step s (.transport (.version v bytes)) t es ds)
      (hw : List.Forall₂ (Framed s.config) es ws) :
      Next s (.line bytes) t ws ds
  /- RFC 4253 section 4.2: a line that is not a valid version 2.0
     identification ends the connection; the reason is
     PROTOCOL_VERSION_NOT_SUPPORTED for another version. A DISCONNECT may
     go out only after this server's own line (`FarewellAfter`). -/
  | badLine (s bytes outputs ws) (hp : s.transport.phase = .version)
      (hbad : ∀ v, s.config.parseLine bytes = some v → ¬v.Valid)
      (hf : FarewellAfter s.transport.sentIdentification (lineReason s.config bytes) outputs)
      (hw : List.Forall₂ (Framed s.config) (emissions s.transport outputs) ws) :
      Next s (.line bytes) (fail s outputs) ws [.failed (lineReason s.config bytes)]
  /- RFC 4253 section 6: the length of packet_length, padding_length,
     payload and padding "MUST be a multiple of the cipher block size or 8,
     whichever is larger. This constraint MUST be enforced, even when using
     stream ciphers", and "There MUST be at least four bytes of padding."
     This specification reads "MUST be enforced" as a duty of the receiver:
     a frame that breaks these rules (`Frame.Aligned`) is never taken
     (ha); it is refused (`rejected`). -/
  | packet (s wire f i t es ds ws) (hp : s.transport.phase ≠ .version)
      (hf : s.transport.frameOf s.config wire = some f)
      (ha : f.Aligned s.transport.incomingKeys.isSome) (hd : s.transport.discardGuess = false)
      (hi : s.config.decode f.payload = some i) (hwire : i.wire = true)
      (hc : i.Carries f.payload) (h : Step s i t es ds)
      (hw : List.Forall₂ (Framed s.config) es ws) :
      Next s (.packet wire) t ws ds
  /- RFC 4253 section 7: "If the other party's guess was wrong, and this
     field was TRUE, the next packet MUST be silently ignored", whatever its
     payload holds. Its framing is still enforced (section 6, ha). -/
  | discard (s wire f) (hc : s.transport.phase ≠ .closed) (hd : s.transport.discardGuess = true)
      (hf : s.transport.frameOf s.config wire = some f)
      (ha : f.Aligned s.transport.incomingKeys.isSome) :
      Next s (.packet wire)
        { s with transport := { account s.transport s.transport true [] with discardGuess := false } }
        [] []
  /- RFC 4253 section 6: a frame that breaks the section 6 padding and
     alignment rules is refused, since "This constraint MUST be enforced".
     Section 6.1: a frame beyond the 6.1 limits may be refused (the limits
     are what a receiver MUST process, not a ceiling it must enforce); so
     may a payload that does not decode or has no step in this state. -/
  | rejected (s wire f outputs ws) (hp : s.transport.phase ≠ .version)
      (hc : s.transport.phase ≠ .closed)
      (hf : s.transport.frameOf s.config wire = some f)
      (hbad : ¬f.Aligned s.transport.incomingKeys.isSome ∨
        (s.transport.discardGuess = false ∧ (¬f.Within s.transport.incomingKeys.isSome ∨
          ∀ i, s.config.decode f.payload = some i →
            i.wire = false ∨ ¬i.Carries f.payload ∨ ¬∃ t es ds, Step s i t es ds)))
      (hfw : Farewell .protocolError outputs)
      (hw : List.Forall₂ (Framed s.config) (emissions s.transport outputs) ws) :
      Next s (.packet wire) (fail s outputs) ws [.failed .protocolError]
  /- RFC 4253 section 6.4 and RFC 5647 section 7.3: a packet whose
     authentication fails ends the connection (MAC_ERROR once keys are in
     use). -/
  | corrupt (s wire outputs ws) (hp : s.transport.phase ≠ .version)
      (hc : s.transport.phase ≠ .closed)
      (hf : s.transport.frameOf s.config wire = none)
      (hfw : Farewell (if s.transport.incomingKeys.isSome then .macError else .protocolError) outputs)
      (hw : List.Forall₂ (Framed s.config) (emissions s.transport outputs) ws) :
      Next s (.packet wire) (fail s outputs) ws
        [.failed (if s.transport.incomingKeys.isSome then .macError else .protocolError)]
  | command (s i t es ds ws) (hi : i.wire = false) (hv : ∀ v l, i ≠ .transport (.version v l))
      (h : Step s i t es ds) (hw : List.Forall₂ (Framed s.config) es ws) :
      Next s (.command i) t ws ds

/- RFC 4253 sections 6, 7, 11.1 and 11.4: every packet that reaches a live
   connection after the version exchange has a transition, provided every
   message a step from here would send fits the section 6.1 payload size. -/
theorem receive_total (s : State) (hp : s.transport.phase ≠ .version)
    (hc : s.transport.phase ≠ .closed)
    (hfit : ∀ i t es ds, Step s i t es ds → ∀ e ∈ es, (s.config.encode e.message).length ≤ 32768)
    (wire : List UInt8) : ∃ t ws ds, Next s (.packet wire) t ws ds := by
  classical
  have frames : ∀ es : List Emission, (∀ e ∈ es, (s.config.encode e.message).length ≤ 32768) →
      ∃ ws, List.Forall₂ (Framed s.config) es ws := by
    intro es
    induction es with
    | nil => intro _; exact ⟨[], .nil⟩
    | cons e es ih =>
      intro hes
      obtain ⟨w, hw⟩ := framing_exists s.config e (hes e (List.mem_cons_self ..))
      obtain ⟨ws, hws⟩ := ih (fun x hx => hes x (List.mem_cons_of_mem _ hx))
      exact ⟨w :: ws, .cons hw hws⟩
  cases hf : s.transport.frameOf s.config wire with
  | none => exact ⟨_, [], _, .corrupt s wire [] [] hp hc hf (Or.inl rfl) .nil⟩
  | some f =>
    by_cases ha : f.Aligned s.transport.incomingKeys.isSome
    · by_cases hd : s.transport.discardGuess = true
      · exact ⟨_, _, _, .discard s wire f hc hd hf ha⟩
      · have hd : s.transport.discardGuess = false := by simpa using hd
        by_cases good : f.Within s.transport.incomingKeys.isSome ∧
            ∃ i, s.config.decode f.payload = some i ∧ i.wire = true ∧ i.Carries f.payload ∧
              ∃ t es ds, Step s i t es ds
        · obtain ⟨-, i, hi, hw, hcar, t, es, ds, h⟩ := good
          obtain ⟨ws, hws⟩ := frames es (hfit i t es ds h)
          exact ⟨t, ws, ds, .packet s wire f i t es ds ws hp hf ha hd hi hw hcar h hws⟩
        · refine ⟨_, [], _, .rejected s wire f [] [] hp hc hf (Or.inr ⟨hd, ?_⟩) (Or.inl rfl) .nil⟩
          by_cases hl : f.Within s.transport.incomingKeys.isSome
          · refine Or.inr fun i hi => ?_
            by_cases hw : i.wire = true
            · by_cases hcar : i.Carries f.payload
              · exact Or.inr (Or.inr fun hs => good ⟨hl, i, hi, hw, hcar, hs⟩)
              · exact Or.inr (Or.inl hcar)
            · exact Or.inl (by simpa using hw)
          · exact Or.inl hl
    · exact ⟨_, [], _, .rejected s wire f [] [] hp hc hf (Or.inl ha) (Or.inl rfl) .nil⟩

/- RFC 4253 sections 4.2 and 11.1: the connection ends on a packet only when
   the packet fails integrity, framing or decoding, or has no step here. A
   packet that opens, is framed by the section 6 rules within the 6.1
   limits, decodes, and has a protocol step is never refused. -/
theorem refuse_only_bad (s t : State) (wire : List UInt8) (ws ds)
    (h : Next s (.packet wire) t ws ds) (hclosed : t.transport.phase = .closed)
    (hs : s.transport.phase ≠ .closed) :
    s.transport.frameOf s.config wire = none ∨
      (∃ f, s.transport.frameOf s.config wire = some f ∧
        (¬f.Aligned s.transport.incomingKeys.isSome ∨ ¬f.Within s.transport.incomingKeys.isSome ∨
          ∀ i, s.config.decode f.payload = some i →
            i.wire = false ∨ ¬i.Carries f.payload ∨ ¬∃ t es ds, Step s i t es ds)) ∨
      (∃ f i es, s.transport.frameOf s.config wire = some f ∧ s.config.decode f.payload = some i ∧
        Step s i t es ds) := by
  cases h with
  | packet _ _ _ _ _ _ _ _ hf _ _ hi _ _ hstep _ =>
    exact Or.inr (Or.inr ⟨_, _, _, hf, hi, hstep⟩)
  | discard => simp at hclosed; exact absurd hclosed hs
  | rejected _ _ _ _ _ _ hf hbad _ _ =>
    refine Or.inr (Or.inl ⟨_, hf, ?_⟩)
    rcases hbad with h | ⟨_, h | h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  | corrupt _ _ _ _ _ hf _ _ => exact Or.inl hf

/- RFC 4253 section 6: "This constraint MUST be enforced": a frame that
   breaks the padding and alignment rules is never taken. -/
theorem misaligned_refused (s t : State) (wire : List UInt8) (f : Frame) (ws ds)
    (h : Next s (.packet wire) t ws ds) (hf : s.transport.frameOf s.config wire = some f)
    (ha : ¬f.Aligned s.transport.incomingKeys.isSome) :
    t = fail s [] ∨ t = fail s [.disconnect .protocolError] := by
  cases h with
  | packet _ _ _ _ _ _ _ _ hf' ha' =>
    rw [hf] at hf'; cases hf'; exact absurd ha' ha
  | discard _ _ _ _ hf' ha' => rw [hf] at hf'; cases hf'; exact absurd ha' ha
  | rejected _ _ _ _ _ _ _ _ hfw _ => rcases hfw with rfl | rfl <;> simp
  | corrupt _ _ _ _ _ hf' _ _ => rw [hf] at hf'; cases hf'

/- RFC 8731 section 3: on the wire, an exchange abort is a DISCONNECT with
   reason KEY_EXCHANGE_FAILED, never a silent close. -/
theorem abort_sends_disconnect (s t : State) (clientKey : List UInt8) (es ds)
    (h : Step s (.transport (.exchange clientKey)) t es ds)
    (hclosed : t.transport.phase = .closed) :
    es.map Emission.message = [.disconnect .keyExchangeFailed] := by
  cases h
  rename_i ht _
  cases ht
  case exchange => simp [afterExchange, account] at hclosed
  case exchangeAbort => simp [emissions, emit]
  case ignore => simp_all

/- Liveness of one channel.

   Fairness here is weak fairness of the engine's own steps: if one of the
   named steps stays enabled, one of them is eventually taken. That is an
   obligation on the engine's scheduler, not an assumption that the step
   happens. Assumptions about the peer and the application are stated
   separately and say what they need from whom. -/

/- RFC 4254 sections 5.2 and 5.3. A run records actual channel transitions;
   it stops only once the close handshake is done and nothing is left to
   deliver. -/
def ChannelRun (states : Nat → Channel) (events : Nat → ChannelMessage) : Prop :=
  ∀ n, (∃ o a, ChannelStep (states n) (events n) (states (n + 1)) o a) ∨
    ((states n).Terminal ∧ (states n).buffered = [] ∧ states (n + 1) = states n)

def ChannelEnabled (c : Channel) (m : ChannelMessage) : Prop := ∃ d o a, ChannelStep c m d o a

/- Weak fairness for a family of engine steps. -/
def ChannelWeakFair (states : Nat → Channel) (events : Nat → ChannelMessage)
    (family : ChannelMessage → Prop) : Prop :=
  ∀ start, (∀ n, start ≤ n → ∃ m, family m ∧ ChannelEnabled (states n) m) →
    ∃ n, start ≤ n ∧ family (events n)

/- RFC 4254 sections 5.2, 5.3 and 6.10: facts every reachable channel keeps.
   Nothing is queued after EOF or CLOSE; no zero-length segment is buffered;
   a pending exit belongs to an ended program; an owed CLOSE (section 6.10)
   follows a sent exit with nothing queued. -/
structure Channel.Sound (c : Channel) : Prop where
  valid : c.Valid
  eofEmpty : c.sentEof = true → c.queued = 0
  closeEmpty : c.sentClose = true → c.queued = 0
  segments : ∀ seg ∈ c.buffered, 0 < seg.2
  exitEnded : c.exit ≠ none → c.exited = true
  owed : c.closeOwed = true → c.exited = true ∧ c.exit = none ∧ c.confirmed = true ∧ c.queued = 0
  outSum : (c.outgoing.map Prod.snd).sum = c.queued
  outPos : ∀ seg ∈ c.outgoing, 0 < seg.2

/- A new channel is sound. -/
theorem fresh_sound (c : Channel) (hv : c.Valid) (hq : c.queued = 0) (hb : c.buffered = [])
    (hx : c.exit = none) (ho : c.closeOwed = false) (hout : c.outgoing = []) : c.Sound :=
  ⟨hv, fun _ => hq, fun _ => hq, by simp [hb], by simp [hx], by simp [ho], by simp [hout, hq],
    by simp [hout]⟩

/- RFC 4254 sections 5.2, 5.3 and 6.10: every channel step keeps soundness. -/
theorem sound_preserved (c d : Channel) (m o a) (h : ChannelStep c m d o a) (hc : c.Sound) :
    d.Sound := by
  obtain ⟨hv, he, hcl, hseg, hx, how, hsum, hpos⟩ := hc
  refine ⟨channel_valid_preserved c d m o a h hv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases h <;> simp_all
  · cases h <;> simp_all
  · cases h
    case data =>
      intro seg hm
      simp only at hm
      split_ifs at hm with hz
      · exact hseg seg hm
      · simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hm
        · exact hseg _ hm
        · rw [hm]; simp only; omega
    case dataExcess =>
      intro seg hm
      simp only at hm
      split_ifs at hm with hz
      · exact hseg seg hm
      · simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hm
        · exact hseg _ hm
        · rw [hm]; simp only; omega
    case delivered =>
      rename_i hb hn _
      intro seg hm
      simp only at hm
      split_ifs at hm with hcount
      · exact hseg seg (by rw [hb]; exact List.mem_cons_of_mem _ hm)
      · simp only [List.mem_cons] at hm
        rcases hm with hm | hm
        · have := hseg _ (by rw [hb]; exact List.mem_cons_self ..)
          rw [hm]
          simp only at this ⊢
          omega
        · exact hseg seg (by rw [hb]; exact List.mem_cons_of_mem _ hm)
    case reset => simp
    case resetUnconfirmed => simp
    all_goals exact hseg
  · cases h <;> simp_all
  · cases h <;> simp_all
  · cases h
    case send =>
      simp only
      split_ifs <;> simp_all
    case emit =>
      rename_i hs hseg' _ _
      simp only
      rw [hs] at hsum
      simp only [List.map_cons, List.sum_cons] at hsum
      split_ifs <;> simp_all <;> omega
    all_goals simp_all
  · cases h
    case send =>
      intro seg hm
      simp only at hm
      split_ifs at hm with hz
      · exact hpos seg hm
      · simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hm
        · exact hpos _ hm
        · rw [hm]; simp only; omega
    case emit =>
      rename_i hs hseg' _ _
      intro seg hm
      simp only at hm
      rw [hs] at hpos
      split_ifs at hm with hb
      · exact hpos seg (List.mem_cons_of_mem _ hm)
      · simp only [List.mem_cons] at hm
        rcases hm with hm | hm
        · rw [hm]; simp only; omega
        · exact hpos seg (List.mem_cons_of_mem _ hm)
    case close => simp
    case reset => simp
    case resetUnconfirmed => simp
    all_goals exact hpos

theorem run_sound (states events) (run : ChannelRun states events) (start : Nat)
    (hs : (states start).Sound) : ∀ n, start ≤ n → (states n).Sound := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hs
  | succ n _ ih =>
    rcases run n with ⟨o, a, h⟩ | ⟨_, _, h⟩
    · exact sound_preserved _ _ _ _ _ h ih
    · rw [h]; exact ih

/- RFC 4254 section 5.2: along a run, cumulative emitted bytes are monotone. -/
theorem run_emitted_monotone (states events) (run : ChannelRun states events)
    (i j : Nat) (h : i ≤ j) : (states i).emitted ≤ (states j).emitted := by
  apply monotone_nat_of_le_succ (fun n => ?_) h
  rcases run n with ⟨o, a, hs⟩ | ⟨_, _, hs⟩
  · exact emitted_monotone _ _ _ _ _ hs
  · rw [hs]

/- Monotone flags: confirmation, reset, the peer's CLOSE and the program's
   end are never undone, and the peer's packet size never changes. -/
theorem channel_flags (c d : Channel) (m o a) (h : ChannelStep c m d o a) :
    (c.confirmed = true → d.confirmed = true) ∧ (c.reset = true → d.reset = true) ∧
      (c.receivedClose = true → d.receivedClose = true) ∧
      (c.sentClose = true → d.sentClose = true) ∧ d.packet = c.packet ∧
      d.localId = c.localId ∧ d.peer = c.peer ∧ d.session = c.session := by
  cases h <;> simp_all

/- What single steps do to the fields progress is measured by. -/
theorem step_confirm (c d : Channel) (o a) (h : ChannelStep c .confirm d o a) :
    d.confirmed = true := by cases h; rfl

theorem step_emit (c d : Channel) (b : Nat) (o a) (h : ChannelStep c (.emit b) d o a) :
    d.emitted = c.emitted + b := by cases h; rfl

theorem step_sendClose (c d : Channel) (o a) (h : ChannelStep c .sendClose d o a) :
    d.sentClose = true := by cases h; rfl

theorem step_read (c d : Channel) (more : Nat) (o a) (h : ChannelStep c (.read more) d o a) :
    d.readCredit = min (2 ^ 64 - 1) (c.readCredit + more) := by cases h; rfl

theorem step_delivered (c d : Channel) (k : Nat) (o a) (h : ChannelStep c (.delivered k) d o a) :
    d.delivered = c.delivered + k := by cases h; rfl

theorem step_owed (c d : Channel) (m o a) (h : ChannelStep c m d o a) (ho : c.closeOwed = true) :
    d.closeOwed = true := by cases h <;> simp_all

theorem run_flags (states events) (run : ChannelRun states events) (i j : Nat) (h : i ≤ j) :
    ((states i).confirmed = true → (states j).confirmed = true) ∧
      ((states i).reset = true → (states j).reset = true) ∧
      ((states i).receivedClose = true → (states j).receivedClose = true) ∧
      ((states i).sentClose = true → (states j).sentClose = true) ∧
      (states j).packet = (states i).packet := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    rcases run j with ⟨o, a, hs⟩ | ⟨_, _, hs⟩
    · have := channel_flags _ _ _ _ _ hs
      exact ⟨fun x => this.1 (ih.1 x), fun x => this.2.1 (ih.2.1 x),
        fun x => this.2.2.1 (ih.2.2.1 x), fun x => this.2.2.2.1 (ih.2.2.2.1 x),
        this.2.2.2.2.1.trans ih.2.2.2.2⟩
    · rw [hs]; exact ih

/- RFC 4254 sections 5.2 and 5.3. SSH promises no per-byte acknowledgements.
   A queued prefix is resolved when emitted or aborted/closed by the peer. -/
def PrefixResolved (c : Channel) (target : Nat) : Prop :=
  target ≤ c.emitted ∨ c.reset = true ∨ c.receivedClose = true

/- Bytes the application handed over are emitted or still queued until a
   reset or the peer's CLOSE. -/
theorem handed_kept (c d : Channel) (m o a) (h : ChannelStep c m d o a)
    (hr : d.reset = false) (hc : d.receivedClose = false) :
    c.emitted + c.queued ≤ d.emitted + d.queued := by
  cases h <;> simp_all

/- RFC 4254 section 5.1: an unconfirmed channel the server has not closed
   can always be confirmed. -/
theorem confirm_enabled (c : Channel) (h : c.confirmed = false) (hc : c.sentClose = false) :
    ChannelEnabled c .confirm := ⟨_, _, _, ChannelStep.confirm c h hc⟩

/- RFC 4254 section 5.2: a nonempty queue on a confirmed channel has an
   enabled one-byte emission unless EOF, CLOSE or reset intervened, provided
   the peer's maximum packet size is not zero. -/
theorem queued_emission_enabled (c : Channel) (hs : c.Sound) (hq : 0 < c.queued)
    (hp : 0 < c.packet)
    (hc : c.confirmed = true) (hr : c.receivedClose = false) (ha : c.reset = false)
    (he : c.sentEof = false) (hclose : c.sentClose = false) :
    ChannelEnabled c (.emit 1) := by
  cases hout : c.outgoing with
  | nil =>
    have := hs.outSum
    rw [hout] at this
    simp at this
    omega
  | cons seg rest =>
    have hpos := hs.outPos seg (by rw [hout]; exact List.mem_cons_self ..)
    obtain ⟨kind, n⟩ := seg
    exact ⟨_, _, _, ChannelStep.emit c 1 kind n rest hc hr he hclose ha (by omega) (by omega)
      hout (by simp at hpos; omega) (by omega) (by cases kind <;> simp [chunkHeader])⟩

/- RFC 4254 section 5.1: under weak fairness of the confirmation step, an
   admitted channel is confirmed or closed by this side. -/
theorem open_progress (states events) (run : ChannelRun states events)
    (fair : ChannelWeakFair states events (· = .confirm)) (start : Nat) :
    ∃ n, start ≤ n ∧ ((states n).confirmed = true ∨ (states n).sentClose = true) := by
  by_contra hdone
  push Not at hdone
  obtain ⟨n, hn, he⟩ := fair start fun n hn =>
    ⟨_, rfl, confirm_enabled _ (by simpa using (hdone n hn).1) (by simpa using (hdone n hn).2)⟩
  rcases run n with ⟨o, a, h⟩ | ⟨ht, _, _⟩
  · rw [he] at h
    exact (hdone (n + 1) (by omega)).1 (step_confirm _ _ _ _ h)
  · exact (hdone n hn).2 ht.1

/- RFC 4254 sections 5.1, 5.2 and 5.3. Bytes the application queued
   (target ≤ emitted + queued) are eventually emitted, or the channel is
   reset or closed by the peer. Needs only weak fairness of the engine's
   confirmation and emission steps: no peer WINDOW_ADJUST is needed for
   bytes already reserved from the advertised window. A peer that
   advertised a maximum packet size of zero cannot be sent data (hp). -/
theorem queued_prefix_progress (states events) (run : ChannelRun states events)
    (start target : Nat) (hs : (states start).Sound) (hp : 0 < (states start).packet)
    (ht : target ≤ (states start).emitted + (states start).queued)
    (fairConfirm : ChannelWeakFair states events (· = .confirm))
    (fairEmit : ChannelWeakFair states events (fun m => ∃ b, 0 < b ∧ m = .emit b)) :
    ∃ n, start ≤ n ∧ PrefixResolved (states n) target := by
  by_contra hdone
  push Not at hdone
  have unres : ∀ n, start ≤ n → target > (states n).emitted ∧ (states n).reset = false ∧
      (states n).receivedClose = false := by
    intro n hn
    have := hdone n hn
    simp only [PrefixResolved, not_or, not_le, Bool.not_eq_true] at this
    exact this
  have sound := run_sound states events run start hs
  -- handed bytes stay emitted or queued
  have kept : ∀ n, start ≤ n → target ≤ (states n).emitted + (states n).queued := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ht
    | succ n hn ih =>
      rcases run n with ⟨o, a, h⟩ | ⟨_, _, h⟩
      · have := handed_kept _ _ _ _ _ h (unres (n + 1) (by omega)).2.1 (unres (n + 1) (by omega)).2.2
        omega
      · rw [h]; exact ih
  have queued : ∀ n, start ≤ n → 0 < (states n).queued := by
    intro n hn
    have := kept n hn
    have := (unres n hn).1
    omega
  have open_ : ∀ n, start ≤ n → (states n).sentEof = false ∧ (states n).sentClose = false := by
    intro n hn
    have hq := queued n hn
    constructor
    · by_contra h
      have := (sound n hn).eofEmpty (by simpa using h)
      omega
    · by_contra h
      have := (sound n hn).closeEmpty (by simpa using h)
      omega
  -- the channel gets confirmed
  obtain ⟨c0, hc0, hconf⟩ : ∃ n, start ≤ n ∧ (states n).confirmed = true := by
    obtain ⟨n, hn, h⟩ := open_progress states events run fairConfirm start
    rcases h with h | h
    · exact ⟨n, hn, h⟩
    · exact absurd h (by simp [(open_ n hn).2])
  -- then emission makes progress until the target is reached
  suffices ∀ k n, c0 ≤ n → target - (states n).emitted = k → False from this _ c0 le_rfl rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n hn hk
    obtain ⟨m, hm, b, hb, he⟩ := fairEmit n fun j hj => by
      have hjs : start ≤ j := by omega
      refine ⟨.emit 1, ⟨1, by omega, rfl⟩, queued_emission_enabled _ (sound j hjs) (queued j hjs) ?_ ?_
        (unres j hjs).2.2 (unres j hjs).2.1 (open_ j hjs).1 (open_ j hjs).2⟩
      · rw [(run_flags states events run start j hjs).2.2.2.2]; exact hp
      · exact (run_flags states events run c0 j (by omega)).1 hconf
    have hms : start ≤ m := by omega
    have grow : (states m).emitted + b = (states (m + 1)).emitted := by
      rcases run m with ⟨o, a, h⟩ | ⟨ht, _, _⟩
      · rw [he] at h
        rw [step_emit _ _ _ _ _ h]
      · exact absurd ht.2 (by simp [(unres m hms).2.2])
    have := run_emitted_monotone states events run n m hm
    have := (unres (m + 1) (by omega)).1
    exact ih (target - (states (m + 1)).emitted) (by omega) (m + 1) (by omega) rfl

/- RFC 4254 section 6.10: "The channel needs to be closed with
   SSH_MSG_CHANNEL_CLOSE after this message." Once an exit is sent, CLOSE
   stays enabled until it is sent, so weak fairness of the engine's CLOSE
   step sends it. -/
theorem exit_then_close (states events) (run : ChannelRun states events) (start : Nat)
    (hs : (states start).Sound) (howed : (states start).closeOwed = true)
    (fair : ChannelWeakFair states events (· = .sendClose)) :
    ∃ n, start ≤ n ∧ (states n).sentClose = true := by
  by_contra hdone
  push Not at hdone
  have sound := run_sound states events run start hs
  have owed : ∀ n, start ≤ n → (states n).closeOwed = true := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact howed
    | succ n hn ih =>
      rcases run n with ⟨o, a, h⟩ | ⟨_, _, h⟩
      · exact step_owed _ _ _ _ _ h ih
      · rw [h]; exact ih
  obtain ⟨n, hn, he⟩ := fair start fun n hn => by
    obtain ⟨-, hx, hc, hq⟩ := (sound n hn).owed (owed n hn)
    exact ⟨_, rfl, _, _, _, ChannelStep.sendClose _ (by simpa using hdone n hn) hq hc hx⟩
  rcases run n with ⟨o, a, h⟩ | ⟨ht, _, _⟩
  · rw [he] at h
    exact hdone (n + 1) (by omega) (step_sendClose _ _ _ _ h)
  · exact hdone n hn ht.1

/- RFC 4254 section 5.3: local closure needs peer cooperation. "Upon
   receiving this message, a party MUST send back an SSH_MSG_CHANNEL_CLOSE":
   the peer's CLOSE is a duty of the peer, which this side cannot force. -/
def CloseFair (states : Nat → Channel) (events : Nat → ChannelMessage) : Prop :=
  ∀ start, (states start).sentClose = true →
    (∀ n, start ≤ n → ¬(states n).Terminal) →
    ∃ n, start ≤ n ∧ events n = .close

/- RFC 4254 section 5.3: with a peer that answers CLOSE, the close
   handshake completes, independent of the channel data window. -/
theorem close_progress (states events) (run : ChannelRun states events)
    (fair : CloseFair states events) (start : Nat) (localClose : (states start).sentClose = true) :
    ∃ n, start ≤ n ∧ (states n).Terminal := by
  classical
  by_contra hdone
  have unresolved : ∀ n, start ≤ n → ¬(states n).Terminal := by
    intro n hn ht
    exact hdone ⟨n, hn, ht⟩
  obtain ⟨n, hn, he⟩ := fair start localClose unresolved
  rcases run n with ⟨o, a, step⟩ | ⟨terminal, _⟩
  · rw [he] at step
    exact unresolved (n + 1) (by omega) (close_handshake _ _ _ _ step).1
  · exact unresolved n hn terminal

/- RFC 4254 section 5.2: cumulative application delivery never decreases. -/
theorem delivered_monotone (c d : Channel) (m o a)
    (h : ChannelStep c m d o a) : c.delivered ≤ d.delivered := by
  cases h <;> simp_all

/- RFC 4254 sections 5.2 and 6.6: receipt does not force an application to
   read. This is the application's side: while data waits and it has given
   no read credit, it eventually gives some. -/
def ReadSupply (states : Nat → Channel) (events : Nat → ChannelMessage) : Prop :=
  ∀ start, (∀ n, start ≤ n → (states n).readCredit = 0 ∧ (states n).buffered ≠ []) →
    ∃ n more, start ≤ n ∧ 0 < more ∧ events n = .read more

theorem run_delivered_monotone (states events) (run : ChannelRun states events)
    (i j : Nat) (h : i ≤ j) : (states i).delivered ≤ (states j).delivered := by
  apply monotone_nat_of_le_succ (fun n => ?_) h
  rcases run n with ⟨o, a, hs⟩ | ⟨_, _, hs⟩
  · exact delivered_monotone _ _ _ _ _ hs
  · rw [hs]

/- Received bytes are delivered or still buffered until a reset. -/
theorem received_kept (c d : Channel) (m o a) (h : ChannelStep c m d o a)
    (hr : d.reset = false) : c.delivered + bufferedBytes c ≤ d.delivered + bufferedBytes d := by
  cases h <;> simp_all [bufferedBytes] <;> (try split_ifs) <;> simp_all <;> omega

/- Read credit is spent only by a positive delivery. -/
theorem credit_kept (c d : Channel) (m o a) (h : ChannelStep c m d o a)
    (hm : ∀ k, 0 < k → m ≠ .delivered k) (hc : 0 < c.readCredit) : 0 < d.readCredit := by
  cases h
  case delivered =>
    rename_i count _ _ _ _
    have h0 : count = 0 := by
      by_contra hne
      exact hm count (by omega) rfl
    simp only [h0, Nat.sub_zero]
    exact hc
  case read => simp only; omega
  all_goals exact hc

/- RFC 4254 sections 5.2 and 6.6. Received bytes (target ≤ delivered +
   buffered) are eventually delivered to the application, or the channel is
   reset, under weak fairness of the engine's delivery step and an
   application that grants read credit. Data that arrived before the
   peer's CLOSE is still delivered. -/
theorem received_prefix_progress (states events) (run : ChannelRun states events)
    (start target : Nat) (hs : (states start).Sound)
    (ht : target ≤ (states start).delivered + bufferedBytes (states start))
    (reads : ReadSupply states events)
    (fairDeliver : ChannelWeakFair states events (fun m => ∃ k, 0 < k ∧ m = .delivered k)) :
    ∃ n, start ≤ n ∧ (target ≤ (states n).delivered ∨ (states n).reset = true) := by
  by_contra hdone
  push Not at hdone
  have unres : ∀ n, start ≤ n → (states n).delivered < target ∧ (states n).reset = false := by
    intro n hn
    obtain ⟨h1, h2⟩ := hdone n hn
    exact ⟨h1, by simpa using h2⟩
  have sound := run_sound states events run start hs
  have kept : ∀ n, start ≤ n → target ≤ (states n).delivered + bufferedBytes (states n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ht
    | succ n hn ih =>
      rcases run n with ⟨o, a, h⟩ | ⟨_, _, h⟩
      · have := received_kept _ _ _ _ _ h (unres (n + 1) (by omega)).2
        omega
      · rw [h]; exact ih
  have waiting : ∀ n, start ≤ n → (states n).buffered ≠ [] := by
    intro n hn hb
    have h1 := kept n hn
    have h2 := (unres n hn).1
    simp only [bufferedBytes, hb, List.map_nil, List.sum_nil, Nat.add_zero] at h1
    omega
  have enabled : ∀ n, start ≤ n → 0 < (states n).readCredit →
      ∃ m, (∃ k, 0 < k ∧ m = .delivered k) ∧ ChannelEnabled (states n) m := by
    intro n hn hr
    obtain ⟨⟨kind, bytes⟩, rest, hb⟩ := List.exists_cons_of_ne_nil (waiting n hn)
    have hpos := (sound n hn).segments (kind, bytes) (by simp [hb])
    exact ⟨_, ⟨1, by omega, rfl⟩, _, _, _,
      ChannelStep.delivered _ kind bytes 1 rest hb (by simp only at hpos; omega) (by omega)⟩
  have creditSoon : ∀ n, start ≤ n → ∃ j, n ≤ j ∧ 0 < (states j).readCredit := by
    intro n hn
    by_contra hno
    push Not at hno
    obtain ⟨j, more, hj, hmore, he⟩ := reads n fun i hi =>
      ⟨by have := hno i hi; omega, waiting i (by omega)⟩
    have hz := hno (j + 1) (by omega)
    rcases run j with ⟨o, a, h⟩ | ⟨_, hb, _⟩
    · rw [he] at h
      rw [step_read _ _ _ _ _ h] at hz
      omega
    · exact waiting j (by omega) hb
  have deliver : ∀ n, start ≤ n → ∃ m k, n ≤ m ∧ 0 < k ∧ events m = .delivered k := by
    intro n hn
    obtain ⟨j, hj, hr⟩ := creditSoon n hn
    by_contra hno
    push Not at hno
    have stays : ∀ i, j ≤ i → 0 < (states i).readCredit := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact hr
      | succ i hi ih =>
        rcases run i with ⟨o, a, h⟩ | ⟨_, _, h⟩
        · exact credit_kept _ _ _ _ _ h (fun k hk he => hno i k (by omega) hk he) ih
        · rw [h]; exact ih
    obtain ⟨m, hm, k, hk, he⟩ := fairDeliver j fun i hi => enabled i (by omega) (stays i hi)
    exact hno m k (by omega) hk he
  suffices ∀ k n, start ≤ n → target - (states n).delivered = k → False from
    this _ start le_rfl rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n hn hk
    obtain ⟨m, c, hm, hc, he⟩ := deliver n hn
    have grow : (states m).delivered + c = (states (m + 1)).delivered := by
      rcases run m with ⟨o, a, h⟩ | ⟨_, hb, _⟩
      · rw [he] at h
        rw [step_delivered _ _ _ _ _ h]
      · exact absurd hb (waiting m (by omega))
    have mono := run_delivered_monotone states events run n m hm
    have := (unres (m + 1) (by omega)).1
    exact ih _ (by omega) (m + 1) (by omega) rfl

/- RFC 4254 section 5.2: a window update step sends WINDOW_ADJUST. -/
theorem consumed_output (c d : Channel) (k : Nat) (o a)
    (h : ChannelStep c (.consumed k) d o a) : o = [.windowAdjust c.peer k] := by
  cases h; rfl

/- Delivered bytes owed back to the peer's window stay owed until a
   WINDOW_ADJUST returns them or this side closes. -/
theorem adjust_kept (c d : Channel) (m o a) (h : ChannelStep c m d o a)
    (hm : ∀ k, 0 < k → m ≠ .consumed k) (hc : d.sentClose = false) (ha : 0 < c.adjust) :
    0 < d.adjust := by
  cases h
  case consumed bytes _ _ _ =>
    have h0 : bytes = 0 := by
      by_contra hne
      exact hm bytes (by omega) rfl
    simp only [h0, Nat.sub_zero]
    exact ha
  case delivered => simp only; split_ifs <;> omega
  all_goals simp_all

/- RFC 4254 section 5.2: "No data may be sent to a channel until a message
   is received to indicate that window space is available", so the peer
   can send again only after a WINDOW_ADJUST. Bytes delivered to the
   application (`adjust`) are returned to the peer's window by a
   WINDOW_ADJUST (`ChannelStep.consumed`), unless this side closes the
   channel first. Needs only weak fairness of the engine's window update
   step. -/
theorem window_reopened (states events) (run : ChannelRun states events)
    (start : Nat) (hs : (states start).Sound) (ha : 0 < (states start).adjust)
    (fairAdjust : ChannelWeakFair states events (fun m => ∃ k, 0 < k ∧ m = .consumed k)) :
    ∃ n, start ≤ n ∧ ((∃ k, 0 < k ∧ events n = .consumed k ∧
      ∃ d o a, ChannelStep (states n) (.consumed k) d o a ∧
        o = [.windowAdjust (states n).peer k]) ∨ (states n).sentClose = true) := by
  by_contra hdone
  push Not at hdone
  have sound := run_sound states events run start hs
  have owed : ∀ n, start ≤ n → 0 < (states n).adjust := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ha
    | succ n hn ih =>
      rcases run n with ⟨o, a, h⟩ | ⟨ht, _, _⟩
      · refine adjust_kept _ _ _ _ _ h (fun k hk he => ?_)
          (by simpa using (hdone (n + 1) (by omega)).2) ih
        rw [he] at h
        exact (hdone n hn).1 k hk he _ _ _ h (consumed_output _ _ _ _ _ h)
      · exact absurd ht.1 (by simpa using (hdone n hn).2)
  obtain ⟨n, hn, k, hk, he⟩ := fairAdjust start fun n hn => by
    have hv := (sound n hn).valid
    have hc : (states n).sentClose = false := by simpa using (hdone n hn).2
    refine ⟨_, ⟨1, by omega, rfl⟩, _, _, _,
      ChannelStep.consumed _ 1 hc (owed n hn) ?_⟩
    unfold Channel.Valid at hv
    have := owed n hn
    unfold modulus
    omega
  rcases run n with ⟨o, a, h⟩ | ⟨ht, _, _⟩
  · rw [he] at h
    exact (hdone n hn).1 k hk he _ _ _ h (consumed_output _ _ _ _ _ h)
  · exact absurd ht.1 (by simpa using (hdone n hn).2)

/- Liveness and safety of the whole connection. -/

/- How a pending entry may change while it stays: name, question, reply
   flag and deadline are fixed; being reported and being answered are never
   undone; the refusals owed ahead of it never grow. -/
def Pending.Grows (p0 p : Pending) : Prop :=
  p0.id = p.id ∧ p0.question = p.question ∧ p0.wantReply = p.wantReply ∧
    p0.deadline = p.deadline ∧ (p0.reported = true → p.reported = true) ∧
    (p0.answer.isSome = true → p.answer.isSome = true) ∧ p.before ≤ p0.before

theorem grows_refl (p : Pending) : p.Grows p := ⟨rfl, rfl, rfl, rfl, id, id, le_rfl⟩

theorem grows_trans (a b c : Pending) (h1 : a.Grows b) (h2 : b.Grows c) : a.Grows c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
    fun h => h2.2.2.2.2.1 (h1.2.2.2.2.1 h), fun h => h2.2.2.2.2.2.1 (h1.2.2.2.2.2.1 h),
    h2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2⟩

/- Every entry after a step was there before, or is new with a fresh name. -/
def PendingFrame (s t : State) : Prop :=
  s.nextPending ≤ t.nextPending ∧
    ∀ p ∈ t.pending, (∃ p0 ∈ s.pending, p0.Grows p) ∨ s.nextPending ≤ p.id

theorem frame_same (s t : State) (hn : s.nextPending ≤ t.nextPending)
    (hp : t.pending = s.pending) : PendingFrame s t :=
  ⟨hn, fun p h => Or.inl ⟨p, hp ▸ h, grows_refl p⟩⟩

theorem frame_filter (s t : State) (P : Pending → Bool) (hn : s.nextPending ≤ t.nextPending)
    (hp : t.pending = s.pending.filter P) : PendingFrame s t :=
  ⟨hn, fun p h => Or.inl ⟨p, (List.mem_filter.mp (hp ▸ h)).1, grows_refl p⟩⟩

theorem frame_filter_if (s t : State) (b : Bool) (P : Pending → Bool)
    (hn : s.nextPending ≤ t.nextPending)
    (hp : t.pending = if b then s.pending.filter P else s.pending) : PendingFrame s t := by
  cases b
  · exact frame_same s t hn (by simpa using hp)
  · exact frame_filter s t P hn (by simpa using hp)

theorem frame_map (s t : State) (f : Pending → Pending) (hf : ∀ x : Pending, x.Grows (f x))
    (hn : s.nextPending ≤ t.nextPending) (hp : t.pending = s.pending.map f) : PendingFrame s t := by
  refine ⟨hn, fun p h => Or.inl ?_⟩
  rw [hp, List.mem_map] at h
  obtain ⟨p0, h0, rfl⟩ := h
  exact ⟨p0, h0, hf p0⟩

theorem frame_append (s t : State) (x : Pending) (hn : s.nextPending ≤ t.nextPending)
    (hp : t.pending = s.pending ++ [x]) (hx : x.id = s.nextPending) : PendingFrame s t := by
  refine ⟨hn, fun p h => ?_⟩
  rw [hp, List.mem_append, List.mem_singleton] at h
  rcases h with h | rfl
  · exact Or.inl ⟨p, h, grows_refl p⟩
  · exact Or.inr (by omega)

theorem frame_nil (s t : State) (hn : s.nextPending ≤ t.nextPending) (hp : t.pending = []) :
    PendingFrame s t := ⟨hn, fun p h => by simp [hp] at h⟩

theorem grows_lapsed (now : Nat) (x : Pending) : x.Grows (refuseLapsed now x) := by
  unfold refuseLapsed
  split_ifs <;> simp [Pending.Grows]

theorem step_pending_frame (s t : State) (i es ds) (h : Step s i t es ds) : PendingFrame s t := by
  cases h
  case transport => split <;> first | exact frame_nil _ _ le_rfl rfl | exact frame_same _ _ le_rfl rfl
  case tick =>
    unfold tickState
    split
    · exact frame_nil _ _ le_rfl rfl
    · exact frame_map _ _ _ (grows_lapsed _) le_rfl rfl
  case channel => exact frame_filter_if _ _ _ _ le_rfl rfl
  all_goals first
    | exact frame_same _ _ (by simp) rfl
    | exact frame_filter _ _ _ (by simp) rfl
    | exact frame_append _ _ _ (by simp) rfl rfl
    | exact frame_nil _ _ le_rfl rfl
    | (refine frame_map _ _ _ ?_ le_rfl rfl
       intro x
       split_ifs <;> simp [Pending.Grows])

theorem next_pending_frame (s t : State) (ev ws ds) (h : Next s ev t ws ds) : PendingFrame s t := by
  cases h
  case line => exact step_pending_frame _ _ _ _ _ ‹_›
  case packet => exact step_pending_frame _ _ _ _ _ ‹_›
  case command => exact step_pending_frame _ _ _ _ _ ‹_›
  case discard => exact frame_same _ _ le_rfl rfl
  all_goals exact frame_nil _ _ le_rfl rfl

/- The local channel numbers in use, whichever side opened the channel. -/
def State.ids (s : State) : List Nat :=
  s.channels.map Channel.localId ++ s.proposed.map Proposed.localId ++ s.asking.map Asking.localId

/- RFC 4254 sections 4, 5.1, 5.3 and 5.4: the facts the connection-level
   theorems rest on. Pending names are below the next name and in arrival
   order; channel numbers are unique and below the next number (section 5.1:
   a number names one channel); every pending channel request names an
   open channel this side has not closed. -/
structure Live (s : State) : Prop where
  below : ∀ p ∈ s.pending, p.id < s.nextPending
  sorted : s.pending.Pairwise (fun a b => a.id < b.id)
  nodup : s.ids.Nodup
  idsBelow : ∀ x ∈ s.ids, x < s.nextChannel
  requests : ∀ p ∈ s.pending, ∀ id r, p.question = .request id r →
    (∃ c ∈ s.channels, c.localId = id) ∧ ∀ c ∈ s.channels, c.localId = id → c.sentClose = false

theorem initial_live (config : Config) (capacity window packet timeout authTimeout maxFailures : Nat) :
    Live (initialState config capacity window packet timeout authTimeout maxFailures) :=
  ⟨by simp [initialState], by simp [initialState], by simp [State.ids, initialState],
    by simp [State.ids, initialState], by simp [initialState]⟩

theorem replace_ids (l : List Channel) (d : Channel) :
    (replaceChannel l d).map Channel.localId = l.map Channel.localId := by
  simp only [replaceChannel, List.map_map]
  congr 1
  funext old
  simp only [Function.comp]
  split_ifs with h <;> simp [h]

theorem mem_replace (l : List Channel) (d c : Channel) (h : c ∈ replaceChannel l d) :
    c = d ∨ (c ∈ l ∧ c.localId ≠ d.localId) := by
  simp only [replaceChannel, List.mem_map] at h
  obtain ⟨old, hold, rfl⟩ := h
  split_ifs with he
  · exact Or.inl rfl
  · exact Or.inr ⟨hold, he⟩

theorem replace_keeps (l : List Channel) (d c : Channel) (h : c ∈ l) (hd : c.localId ≠ d.localId) :
    c ∈ replaceChannel l d := by
  simp only [replaceChannel, List.mem_map]
  exact ⟨c, h, by simp [hd]⟩

theorem replace_has (l : List Channel) (d c : Channel) (h : c ∈ l) (hd : c.localId = d.localId) :
    d ∈ replaceChannel l d := by
  simp only [replaceChannel, List.mem_map]
  exact ⟨c, h, by simp [hd]⟩

theorem same_id (l : List Channel) (hl : (l.map Channel.localId).Nodup) (a b : Channel)
    (ha : a ∈ l) (hb : b ∈ l) (h : a.localId = b.localId) : a = b :=
  List.inj_on_of_nodup_map hl ha hb h

theorem channel_ids_nodup (s : State) (h : s.ids.Nodup) : (s.channels.map Channel.localId).Nodup := by
  unfold State.ids at h
  exact (List.nodup_append.mp (List.nodup_append.mp h).1).1

theorem live_congr (s t : State) (hl : Live s) (hp : t.pending = s.pending)
    (hn : s.nextPending ≤ t.nextPending) (hc : t.channels = s.channels)
    (hpr : t.proposed = s.proposed) (ha : t.asking = s.asking)
    (hnc : s.nextChannel ≤ t.nextChannel) : Live t := by
  obtain ⟨hb, hs, hd, hi, hr⟩ := hl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p h; rw [hp] at h; have := hb p h; omega
  · rw [hp]; exact hs
  · simp only [State.ids, hc, hpr, ha]; exact hd
  · intro x h; simp only [State.ids, hc, hpr, ha] at h; have := hi x h; omega
  · rw [hp, hc]; exact hr

theorem live_nil (t : State) (hp : t.pending = []) (hc : t.channels = [])
    (hpr : t.proposed = []) (ha : t.asking = []) : Live t :=
  ⟨by simp [hp], by simp [hp], by simp [State.ids, hc, hpr, ha], by simp [State.ids, hc, hpr, ha],
    by simp [hp]⟩

theorem live_map (s t : State) (hl : Live s) (f : Pending → Pending)
    (hf : ∀ x : Pending, (f x).id = x.id ∧ (f x).question = x.question)
    (hp : t.pending = s.pending.map f) (hn : t.nextPending = s.nextPending)
    (hc : t.channels = s.channels) (hpr : t.proposed = s.proposed) (ha : t.asking = s.asking)
    (hnc : t.nextChannel = s.nextChannel) : Live t := by
  obtain ⟨hb, hs, hd, hi, hr⟩ := hl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p h
    rw [hp, List.mem_map] at h
    obtain ⟨p0, h0, rfl⟩ := h
    rw [(hf p0).1, hn]; exact hb p0 h0
  · rw [hp, List.pairwise_map]
    exact hs.imp fun {a b} h => by rw [(hf a).1, (hf b).1]; exact h
  · simp only [State.ids, hc, hpr, ha]; exact hd
  · intro x h; simp only [State.ids, hc, hpr, ha] at h; rw [hnc]; exact hi x h
  · intro p h id r hq
    rw [hp, List.mem_map] at h
    obtain ⟨p0, h0, rfl⟩ := h
    rw [hc]
    exact hr p0 h0 id r ((hf p0).2 ▸ hq)

theorem live_filter (s t : State) (hl : Live s) (P : Pending → Bool)
    (hp : t.pending = s.pending.filter P) (hn : t.nextPending = s.nextPending)
    (hc : t.channels = s.channels) (hpr : t.proposed = s.proposed) (ha : t.asking = s.asking)
    (hnc : t.nextChannel = s.nextChannel) : Live t := by
  obtain ⟨hb, hs, hd, hi, hr⟩ := hl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p h; rw [hp, List.mem_filter] at h; rw [hn]; exact hb p h.1
  · rw [hp]; exact hs.filter P
  · simp only [State.ids, hc, hpr, ha]; exact hd
  · intro x h; simp only [State.ids, hc, hpr, ha] at h; rw [hnc]; exact hi x h
  · intro p h id r hq
    rw [hp, List.mem_filter] at h
    rw [hc]
    exact hr p h.1 id r hq

theorem live_append (s t : State) (hl : Live s) (x : Pending)
    (hx : x.id = s.nextPending) (hq : ∀ id r, x.question = .request id r →
      (∃ c ∈ s.channels, c.localId = id) ∧ ∀ c ∈ s.channels, c.localId = id → c.sentClose = false)
    (hp : t.pending = s.pending ++ [x]) (hn : t.nextPending = s.nextPending + 1)
    (hc : t.channels = s.channels) (hpr : t.proposed = s.proposed) (ha : t.asking = s.asking)
    (hnc : t.nextChannel = s.nextChannel) : Live t := by
  obtain ⟨hb, hs, hd, hi, hr⟩ := hl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p h
    rw [hp, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · have := hb p h; omega
    · omega
  · rw [hp, List.pairwise_append]
    refine ⟨hs, List.pairwise_singleton _ _, fun a ha b hb' => ?_⟩
    rw [List.mem_singleton] at hb'
    subst hb'
    have := hb a ha
    omega
  · simp only [State.ids, hc, hpr, ha]; exact hd
  · intro y h; simp only [State.ids, hc, hpr, ha] at h; rw [hnc]; exact hi y h
  · intro p h id r hpq
    rw [hp, List.mem_append, List.mem_singleton] at h
    rw [hc]
    rcases h with h | rfl
    · exact hr p h id r hpq
    · exact hq id r hpq

/- Requests stay valid when channels change by replacing one channel with
   a successor that keeps its number. -/
theorem requests_replace (pending : List Pending) (l : List Channel) (c d : Channel)
    (hcl : c ∈ l) (hid : d.localId = c.localId)
    (hr : ∀ p ∈ pending, ∀ id r, p.question = .request id r →
      (∃ c ∈ l, c.localId = id) ∧ ∀ c ∈ l, c.localId = id → c.sentClose = false)
    (pending' : List Pending)
    (hp : ∀ p ∈ pending', p ∈ pending ∧ (d.sentClose = true → p.owner ≠ .channel c.localId)) :
    ∀ p ∈ pending', ∀ id r, p.question = .request id r →
      (∃ c ∈ replaceChannel l d, c.localId = id) ∧
        ∀ c' ∈ replaceChannel l d, c'.localId = id → c'.sentClose = false := by
  intro p h id r hq
  obtain ⟨hmem, hown⟩ := hp p h
  obtain ⟨⟨c0, hc0, hc0id⟩, hall⟩ := hr p hmem id r hq
  by_cases hsame : id = c.localId
  · subst hsame
    have hd : d.sentClose = false := by
      by_contra hne
      exact hown (by simpa using hne) (by simp [Pending.owner, hq, Question.owner])
    refine ⟨⟨d, replace_has l d c hcl hid.symm, hid⟩, fun c' hc' hc'id => ?_⟩
    rcases mem_replace l d c' hc' with rfl | ⟨_, hne⟩
    · exact hd
    · exact absurd (hc'id.trans hid.symm) hne
  · refine ⟨⟨c0, replace_keeps l d c0 hc0 (by rw [hid]; exact hc0id ▸ hsame), hc0id⟩,
      fun c' hc' hc'id => ?_⟩
    rcases mem_replace l d c' hc' with rfl | ⟨hin, _⟩
    · exact absurd (hc'id.symm.trans hid) hsame
    · exact hall c' hin hc'id

theorem flush_owner_filter (pending : List Pending) (c : Channel) :
    ∀ p ∈ pending.filter (fun q => q.owner ≠ .channel c.localId),
      p ∈ pending ∧ (True → p.owner ≠ .channel c.localId) := by
  intro p h
  rw [List.mem_filter] at h
  exact ⟨h.1, fun _ => by simpa using h.2⟩

theorem nodup_add (L S : List Nat) (n : Nat) (hperm : L.Perm (S ++ [n])) (hd : S.Nodup)
    (hi : ∀ x ∈ S, x < n) : L.Nodup := by
  rw [hperm.nodup_iff, List.nodup_append]
  refine ⟨hd, List.nodup_singleton _, fun a ha b hb => ?_⟩
  rw [List.mem_singleton] at hb
  have := hi a ha
  omega

theorem below_add (L S : List Nat) (n : Nat) (hperm : L.Perm (S ++ [n]))
    (hi : ∀ x ∈ S, x < n) : ∀ x ∈ L, x < n + 1 := by
  intro x hx
  rw [hperm.mem_iff, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · have := hi x hx; omega
  · omega

theorem below_sub (L S : List Nat) (n : Nat) (hsub : L.Sublist S) (hi : ∀ x ∈ S, x < n) :
    ∀ x ∈ L, x < n := fun x hx => hi x (hsub.subset hx)

theorem below_perm (L S : List Nat) (n : Nat) (hperm : L.Perm S) (hi : ∀ x ∈ S, x < n) :
    ∀ x ∈ L, x < n := fun x hx => hi x (hperm.mem_iff.mp hx)

theorem perm_first (A B C : List Nat) (n : Nat) :
    ((A ++ [n]) ++ B ++ C).Perm ((A ++ B ++ C) ++ [n]) := by
  have e1 : (A ++ [n]) ++ B ++ C = A ++ ([n] ++ (B ++ C)) := by simp
  have e2 : (A ++ B ++ C) ++ [n] = A ++ ((B ++ C) ++ [n]) := by simp
  rw [e1, e2]
  exact List.Perm.append_left A List.perm_append_comm

theorem perm_second (A B C : List Nat) (n : Nat) :
    (A ++ (B ++ [n]) ++ C).Perm ((A ++ B ++ C) ++ [n]) := by
  have e1 : A ++ (B ++ [n]) ++ C = (A ++ B) ++ ([n] ++ C) := by simp
  have e2 : (A ++ B ++ C) ++ [n] = (A ++ B) ++ (C ++ [n]) := by simp
  rw [e1, e2]
  exact List.Perm.append_left _ List.perm_append_comm

theorem perm_third (A B C : List Nat) (n : Nat) :
    (A ++ B ++ (C ++ [n])).Perm ((A ++ B ++ C) ++ [n]) := by
  simp

/- Taking one element out of a duplicate-free list by its number leaves
   the others. -/
theorem move_perm {α} (l : List α) (f : α → Nat) (a : α) (ha : a ∈ l) (hd : (l.map f).Nodup) :
    (f a :: (l.filter (fun x => decide (f x ≠ f a))).map f).Perm (l.map f) := by
  have hm : f a ∈ l.map f := List.mem_map_of_mem ha
  have hp := List.perm_cons_erase hm
  rw [hd.erase_eq_filter] at hp
  have he : (l.filter (fun x => decide (f x ≠ f a))).map f = (l.map f).filter (· != f a) := by
    rw [List.filter_map]
    congr 1
  rw [he]
  exact hp.symm

theorem ids_nodup_parts (s : State) (hd : s.ids.Nodup) :
    (s.proposed.map Proposed.localId).Nodup ∧ (s.asking.map Asking.localId).Nodup := by
  unfold State.ids at hd
  rw [List.nodup_append] at hd
  exact ⟨(List.nodup_append.mp hd.1).2.1, hd.2.1⟩

/- RFC 4254 sections 4, 5.1, 5.3 and 5.4: every protocol step keeps the
   connection facts. -/
theorem step_live (s t : State) (i es ds) (h : Step s i t es ds) (hl : Live s) : Live t := by
  have hd := hl.nodup
  have hi := hl.idsBelow
  have hcn := channel_ids_nodup s hd
  cases h
  case transport =>
    split
    · exact live_nil _ rfl rfl rfl rfl
    · exact live_congr _ _ hl rfl le_rfl rfl rfl rfl le_rfl
  case tick =>
    unfold tickState
    split
    · exact live_nil _ rfl rfl rfl rfl
    · refine live_map _ _ hl _ (fun x => ?_) rfl rfl rfl rfl rfl rfl
      unfold refuseLapsed
      split_ifs <;> simp
  case password => exact live_append _ _ hl _ rfl (by simp) rfl rfl rfl rfl rfl rfl
  case globalRequest => exact live_append _ _ hl _ rfl (by simp) rfl rfl rfl rfl rfl rfl
  case request c _ _ _ _ hc hclose _ _ _ _ _ _ =>
    refine live_append _ _ hl _ rfl (fun id r hq => ?_) rfl rfl rfl rfl rfl rfl
    simp only [Question.request.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    exact ⟨⟨c, hc, rfl⟩, fun c' hc' hid => (same_id _ hcn c' c hc' hc hid) ▸ hclose⟩
  case reported =>
    refine live_map _ _ hl _ (fun x => ?_) rfl rfl rfl rfl rfl rfl
    split_ifs <;> simp
  case decision =>
    refine live_map _ _ hl _ (fun x => ?_) rfl rfl rfl rfl rfl rfl
    split_ifs <;> simp
  case refuseFirst =>
    refine live_map _ _ hl _ (fun x => ?_) rfl rfl rfl rfl rfl rfl
    split_ifs <;> simp
  case passwordAnswer => exact live_filter _ _ hl _ rfl rfl rfl rfl rfl rfl
  case globalAnswer => exact live_filter _ _ hl _ rfl rfl rfl rfl rfl rfl
  case disconnect => exact live_nil _ rfl rfl rfl rfl
  case passwordLimit => exact live_nil _ rfl rfl rfl rfl
  case refuseAuthLimit => exact live_nil _ rfl rfl rfl rfl
  case refuseAuthFirst =>
    refine live_map _ _ hl _ (fun x => ?_) rfl rfl rfl rfl rfl rfl
    split_ifs <;> simp
  case windowExceeded => exact live_nil _ rfl rfl rfl rfl
  case «open» =>
    obtain ⟨hb, hs, -, -, hr⟩ := hl
    refine ⟨hb, hs, ?_, ?_, fun p hp id r hq => ?_⟩
    · simp only [State.ids, List.map_append, List.map_cons, List.map_nil]
      exact nodup_add _ _ _ (perm_first _ _ _ _) hd hi
    · simp only [State.ids, List.map_append, List.map_cons, List.map_nil]
      exact below_add _ _ _ (perm_first _ _ _ _) hi
    obtain ⟨⟨c0, hc0, hc0id⟩, hall⟩ := hr p hp id r hq
    refine ⟨⟨c0, List.mem_append_left _ hc0, hc0id⟩, fun c' hc' hid => ?_⟩
    rcases List.mem_append.mp hc' with hc' | hc'
    · exact hall c' hc' hid
    · rw [List.mem_singleton] at hc'; subst hc'; rfl
  case openRequest =>
    obtain ⟨hb, hs, -, -, hr⟩ := hl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    rotate_left 2
    · simp only [State.ids, List.map_append, List.map_cons, List.map_nil]
      exact nodup_add _ _ _ (perm_second _ _ _ _) hd hi
    · simp only [State.ids, List.map_append, List.map_cons, List.map_nil]
      exact below_add _ _ _ (perm_second _ _ _ _) hi
    rotate_left 1
    · intro p hp
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · have := hb p hp; simp only; omega
      · simp only; omega
    · rw [List.pairwise_append]
      refine ⟨hs, List.pairwise_singleton _ _, fun a ha b hb' => ?_⟩
      rw [List.mem_singleton] at hb'
      subst hb'
      have := hb a ha
      simp only
      omega
    · intro p hp id r hq
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hr p hp id r hq
      · simp at hq
  case localOpen =>
    obtain ⟨hb, hs, -, -, hr⟩ := hl
    refine ⟨hb, hs, ?_, ?_, hr⟩
    · simp only [State.ids, List.map_append, List.map_cons, List.map_nil]
      exact nodup_add _ _ _ (perm_third _ _ _ _) hd hi
    · simp only [State.ids, List.map_append, List.map_cons, List.map_nil]
      exact below_add _ _ _ (perm_third _ _ _ _) hi
  case localX11 _ _ _ g _ hg _ _ hclose _ _ =>
    obtain ⟨hb, hs, -, -, hr⟩ := hl
    refine ⟨hb, hs, ?_, ?_, ?_⟩
    · simp only [State.ids, List.map_append, List.map_cons, List.map_nil, replace_ids]
      exact nodup_add _ _ _ (perm_third _ _ _ _) hd hi
    · simp only [State.ids, List.map_append, List.map_cons, List.map_nil, replace_ids]
      exact below_add _ _ _ (perm_third _ _ _ _) hi
    exact requests_replace s.pending s.channels g
      { g with x11 := if g.x11 = .single then .off else g.x11 } hg rfl hr s.pending
      (fun p hp => ⟨hp, fun h => absurd h (by simp [hclose])⟩)
  case openSent =>
    obtain ⟨hb, hs, -, -, hr⟩ := hl
    have he : ∀ a : Asking, (s.asking.map (fun old =>
        if old.localId = a.localId then { old with sent := true } else old)).map Asking.localId =
        s.asking.map Asking.localId := by
      intro a
      simp only [List.map_map]
      congr 1
      funext old
      simp only [Function.comp]
      split_ifs <;> rfl
    refine ⟨hb, hs, ?_, ?_, hr⟩
    · simp only [State.ids, he]; exact hd
    · simp only [State.ids, he]; exact hi
  case openFailed a _ _ _ _ =>
    obtain ⟨hb, hs, -, -, hr⟩ := hl
    have hsub : (s.channels.map Channel.localId ++ s.proposed.map Proposed.localId ++
        (s.asking.filter (fun old => decide (old.localId ≠ a.localId))).map Asking.localId).Sublist s.ids :=
      (List.filter_sublist.map _).append_left _
    exact ⟨hb, hs, List.Nodup.sublist hsub hd, below_sub _ _ _ hsub hi, hr⟩
  case retire c _ hc _ _ =>
    obtain ⟨hb, hs, -, -, hr⟩ := hl
    have hsub : ((s.channels.filter (fun old => decide (old.localId ≠ c.localId))).map
        Channel.localId ++ s.proposed.map Proposed.localId ++ s.asking.map Asking.localId).Sublist
        s.ids :=
      ((List.filter_sublist.map _).append_right _).append_right _
    refine ⟨fun p hp => hb p (List.mem_filter.mp hp).1, hs.filter _, List.Nodup.sublist hsub hd,
      below_sub _ _ _ hsub hi, ?_⟩
    intro p hp id r hq
    rw [List.mem_filter] at hp
    obtain ⟨⟨c0, hc0, hc0id⟩, hall⟩ := hr p hp.1 id r hq
    have hne : id ≠ c.localId := by
      intro he
      simp [Pending.owner, hq, Question.owner, he] at hp
    refine ⟨⟨c0, List.mem_filter.mpr ⟨hc0, by simp [hc0id, hne]⟩, hc0id⟩, fun c' hc' hid => ?_⟩
    exact hall c' (List.mem_filter.mp hc').1 hid
  case openAnswer p q kind accepted _ hpm _ _ _ _ =>
    obtain ⟨hb, hs, -, -, hr⟩ := hl
    have hpn := (ids_nodup_parts s hd).1
    have hpb : ∀ x ∈ s.pending.filter (fun old => decide (old.id ≠ q.id)), x.id < s.nextPending :=
      fun x hx => hb x (List.mem_filter.mp hx).1
    cases accepted
    · have hsub : (s.channels.map Channel.localId ++
          (s.proposed.filter (fun old => decide (old.localId ≠ p.localId))).map Proposed.localId ++
          s.asking.map Asking.localId).Sublist s.ids :=
        ((List.filter_sublist.map _).append_left _).append_right _
      refine ⟨hpb, hs.filter _, List.Nodup.sublist hsub hd, below_sub _ _ _ hsub hi, ?_⟩
      intro x hx id r hq
      exact hr x (List.mem_filter.mp hx).1 id r hq
    · have hperm : (s.channels.map Channel.localId ++ [p.localId] ++
          (s.proposed.filter (fun old => decide (old.localId ≠ p.localId))).map Proposed.localId ++
          s.asking.map Asking.localId).Perm s.ids := by
        have hm := move_perm s.proposed Proposed.localId p hpm hpn
        unfold State.ids
        have e : s.channels.map Channel.localId ++ [p.localId] ++
            (s.proposed.filter (fun old => decide (old.localId ≠ p.localId))).map Proposed.localId ++
            s.asking.map Asking.localId = s.channels.map Channel.localId ++
            (p.localId :: (s.proposed.filter (fun old => decide (old.localId ≠ p.localId))).map
              Proposed.localId) ++ s.asking.map Asking.localId := by simp
        rw [e]
        exact (hm.append_left _).append_right _
      refine ⟨hpb, hs.filter _, ?_, ?_, ?_⟩
      · simp only [State.ids, List.map_append, List.map_cons, List.map_nil, ite_true]
        exact hperm.nodup_iff.mpr hd
      · simp only [State.ids, List.map_append, List.map_cons, List.map_nil, ite_true]
        exact below_perm _ _ _ hperm hi
      · intro x hx id r hq
        obtain ⟨⟨c0, hc0, hc0id⟩, hall⟩ := hr x (List.mem_filter.mp hx).1 id r hq
        simp only [ite_true]
        refine ⟨⟨c0, List.mem_append_left _ hc0, hc0id⟩, fun c' hc' hid => ?_⟩
        rcases List.mem_append.mp hc' with hc' | hc'
        · exact hall c' hc' hid
        · rw [List.mem_singleton] at hc'; subst hc'; rfl
  case openConfirmed a peer window packet _ ha _ _ _ _ _ =>
    obtain ⟨hb, hs, -, -, hr⟩ := hl
    have han := (ids_nodup_parts s hd).2
    have hperm : (s.channels.map Channel.localId ++ [a.localId] ++ s.proposed.map Proposed.localId ++
        (s.asking.filter (fun old => decide (old.localId ≠ a.localId))).map Asking.localId).Perm
        s.ids := by
      have hm := move_perm s.asking Asking.localId a ha han
      unfold State.ids
      have e : s.channels.map Channel.localId ++ [a.localId] ++ s.proposed.map Proposed.localId ++
          (s.asking.filter (fun old => decide (old.localId ≠ a.localId))).map Asking.localId =
          s.channels.map Channel.localId ++ ([a.localId] ++ (s.proposed.map Proposed.localId ++
          (s.asking.filter (fun old => decide (old.localId ≠ a.localId))).map Asking.localId)) := by
        simp
      have e2 : s.channels.map Channel.localId ++ s.proposed.map Proposed.localId ++
          s.asking.map Asking.localId = s.channels.map Channel.localId ++
          (s.proposed.map Proposed.localId ++ s.asking.map Asking.localId) := by simp
      rw [e, e2]
      refine List.Perm.append_left _ ?_
      refine List.perm_append_comm.trans ?_
      rw [List.append_assoc]
      refine List.Perm.append_left _ ?_
      exact List.perm_append_comm.trans hm
    refine ⟨hb, hs, ?_, ?_, ?_⟩
    · simp only [State.ids, List.map_append, List.map_cons, List.map_nil]
      exact hperm.nodup_iff.mpr hd
    · simp only [State.ids, List.map_append, List.map_cons, List.map_nil]
      exact below_perm _ _ _ hperm hi
    · intro x hx id r hq
      obtain ⟨⟨c0, hc0, hc0id⟩, hall⟩ := hr x hx id r hq
      refine ⟨⟨c0, List.mem_append_left _ hc0, hc0id⟩, fun c' hc' hid => ?_⟩
      rcases List.mem_append.mp hc' with hc' | hc'
      · exact hall c' hc' hid
      · rw [List.mem_singleton] at hc'; subst hc'; rfl
  case channel c d m _ _ _ hc hstep _ =>
    obtain ⟨hb, hs, -, -, hr⟩ := hl
    have hid := (channel_flags c d m _ _ hstep).2.2.2.2.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      cases hds : d.sentClose <;> simp only [hds] at hx <;>
        first | exact hb x hx | exact hb x (List.mem_filter.mp hx).1
    · show List.Pairwise _ (if d.sentClose = true then _ else _)
      split
      · exact hs.filter _
      · exact hs
    · simp only [State.ids, replace_ids]; exact hd
    · simp only [State.ids, replace_ids]; exact hi
    · refine requests_replace s.pending s.channels c d hc hid hr _ (fun p hp => ?_)
      cases hds : d.sentClose <;> simp only [hds] at hp ⊢
      · exact ⟨hp, fun h => absurd h (by simp)⟩
      · exact (flush_owner_filter s.pending c p hp)
  case badWrite c _ _ d _ _ hc _ _ hstep =>
    obtain ⟨hb, hs, -, -, hr⟩ := hl
    have hid := (channel_flags c d _ _ _ hstep).2.2.2.2.2.1
    refine ⟨fun x hx => hb x (List.mem_filter.mp hx).1, hs.filter _, ?_, ?_, ?_⟩
    · simp only [State.ids, replace_ids]; exact hd
    · simp only [State.ids, replace_ids]; exact hi
    · exact requests_replace s.pending s.channels c d hc hid hr _
        (fun p hp => (flush_owner_filter s.pending c p hp).imp_right fun h _ => h trivial)
  case badExit c _ d _ _ hc _ _ _ _ hstep =>
    obtain ⟨hb, hs, -, -, hr⟩ := hl
    have hid := (channel_flags c d _ _ _ hstep).2.2.2.2.2.1
    refine ⟨fun x hx => hb x (List.mem_filter.mp hx).1, hs.filter _, ?_, ?_, ?_⟩
    · simp only [State.ids, replace_ids]; exact hd
    · simp only [State.ids, replace_ids]; exact hi
    · exact requests_replace s.pending s.channels c d hc hid hr _
        (fun p hp => (flush_owner_filter s.pending c p hp).imp_right fun h _ => h trivial)
  case requestLimit c _ _ _ d _ _ hc _ _ _ hstep =>
    obtain ⟨hb, hs, -, -, hr⟩ := hl
    have hid := (channel_flags c d _ _ _ hstep).2.2.2.2.2.1
    refine ⟨fun x hx => hb x (List.mem_filter.mp hx).1, hs.filter _, ?_, ?_, ?_⟩
    · simp only [State.ids, replace_ids]; exact hd
    · simp only [State.ids, replace_ids]; exact hi
    · exact requests_replace s.pending s.channels c d hc hid hr _
        (fun p hp => (flush_owner_filter s.pending c p hp).imp_right fun h _ => h trivial)
  case requestAnswer c q request proposed _ hc hclose _ _ _ _ =>
    obtain ⟨hb, hs, -, -, hr⟩ := hl
    refine ⟨fun x hx => hb x (List.mem_filter.mp hx).1, hs.filter _, ?_, ?_, ?_⟩
    · simp only [State.ids, replace_ids]; exact hd
    · simp only [State.ids, replace_ids]; exact hi
    · exact requests_replace s.pending s.channels c
        { c with
          started := c.started || (acceptRequest request c.started proposed && request.starts),
          x11 := grantAfter request (acceptRequest request c.started proposed) c.x11 } hc rfl hr _
        (fun p hp => ⟨(List.mem_filter.mp hp).1, fun h => absurd h (by simp [hclose])⟩)
  all_goals exact live_congr _ _ hl rfl le_rfl rfl rfl rfl le_rfl

theorem next_live (s t : State) (ev ws ds) (h : Next s ev t ws ds) (hl : Live s) : Live t := by
  cases h
  case line => exact step_live _ _ _ _ _ ‹_› hl
  case packet => exact step_live _ _ _ _ _ ‹_› hl
  case command => exact step_live _ _ _ _ _ ‹_› hl
  case discard => exact live_congr _ _ hl rfl le_rfl rfl rfl rfl le_rfl
  all_goals exact live_nil _ rfl rfl rfl rfl

/- RFC 4254 sections 4 and 7.2; RFC 4252 section 5: the facts the reply
   theorems for global requests, direct-tcpip opens and passwords rest on.
   A pending open names exactly one channel the peer is opening; only
   reply-wanted global and password requests have refusals owed ahead of
   them. -/
structure Owed (s : State) : Prop where
  opens : ∀ p ∈ s.pending, ∀ id k, p.question = .open id k → ∃ x ∈ s.proposed, x.localId = id
  openOnce : ∀ p ∈ s.pending, ∀ p' ∈ s.pending, ∀ id k k', p.question = .open id k →
    p'.question = .open id k' → p.id = p'.id
  quiet : ∀ p ∈ s.pending, 0 < p.before →
    p.wantReply = true ∧ (p.question = .password ∨ ∃ g, p.question = .global g)

theorem initial_owed (config : Config) (capacity window packet timeout authTimeout maxFailures : Nat) :
    Owed (initialState config capacity window packet timeout authTimeout maxFailures) :=
  ⟨by simp [initialState], by simp [initialState], by simp [initialState]⟩

theorem owed_grows (s t : State) (ho : Owed s) (hpr : t.proposed = s.proposed)
    (h : ∀ p ∈ t.pending, ∃ p0 ∈ s.pending, p0.Grows p) : Owed t := by
  refine ⟨fun p hp id k hq => ?_, fun p hp p' hp' id k k' hq hq' => ?_, fun p hp hb => ?_⟩
  · obtain ⟨p0, h0, hg⟩ := h p hp
    rw [hpr]
    exact ho.opens p0 h0 id k (hg.2.1.trans hq)
  · obtain ⟨p0, h0, hg⟩ := h p hp
    obtain ⟨p0', h0', hg'⟩ := h p' hp'
    rw [← hg.1, ← hg'.1]
    exact ho.openOnce p0 h0 p0' h0' id k k' (hg.2.1.trans hq) (hg'.2.1.trans hq')
  · obtain ⟨p0, h0, hg⟩ := h p hp
    have := ho.quiet p0 h0 (lt_of_lt_of_le hb hg.2.2.2.2.2.2)
    rw [← hg.2.1, ← hg.2.2.1]
    exact this

theorem owed_same (s t : State) (ho : Owed s) (hpr : t.proposed = s.proposed)
    (hp : t.pending = s.pending) : Owed t :=
  owed_grows s t ho hpr fun p h => ⟨p, hp ▸ h, grows_refl p⟩

theorem owed_filter (s t : State) (ho : Owed s) (P : Pending → Bool)
    (hpr : t.proposed = s.proposed) (hp : t.pending = s.pending.filter P) : Owed t :=
  owed_grows s t ho hpr fun p h => ⟨p, (List.mem_filter.mp (hp ▸ h)).1, grows_refl p⟩

theorem owed_map (s t : State) (ho : Owed s) (f : Pending → Pending)
    (hf : ∀ x : Pending, x.Grows (f x))
    (hpr : t.proposed = s.proposed) (hp : t.pending = s.pending.map f) : Owed t := by
  refine owed_grows s t ho hpr fun p h => ?_
  rw [hp, List.mem_map] at h
  obtain ⟨p0, h0, rfl⟩ := h
  exact ⟨p0, h0, hf p0⟩

theorem owed_nil (t : State) (hp : t.pending = []) : Owed t :=
  ⟨by simp [hp], by simp [hp], by simp [hp]⟩

theorem owed_append (s t : State) (ho : Owed s) (x : Pending)
    (hx : ∀ id k, x.question ≠ .open id k)
    (hq : 0 < x.before → x.wantReply = true ∧ (x.question = .password ∨ ∃ g, x.question = .global g))
    (hpr : t.proposed = s.proposed) (hp : t.pending = s.pending ++ [x]) : Owed t := by
  refine ⟨fun p h id k hpq => ?_, fun p h p' h' id k k' hpq hpq' => ?_, fun p h hb => ?_⟩
  · rw [hp, List.mem_append, List.mem_singleton] at h
    rw [hpr]
    rcases h with h | rfl
    · exact ho.opens p h id k hpq
    · exact absurd hpq (hx id k)
  · rw [hp, List.mem_append, List.mem_singleton] at h h'
    rcases h with h | rfl
    · rcases h' with h' | rfl
      · exact ho.openOnce p h p' h' id k k' hpq hpq'
      · exact absurd hpq' (hx id k')
    · exact absurd hpq (hx id k)
  · rw [hp, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact ho.quiet p h hb
    · exact hq hb

theorem grows_before (x : Pending) (b : Nat) (hb : b ≤ x.before) :
    x.Grows { x with before := b } := by
  simp [Pending.Grows, hb]

/- Every protocol step keeps these facts. -/
theorem step_owes (s t : State) (i es ds) (h : Step s i t es ds) (hl : Live s) (ho : Owed s) :
    Owed t := by
  cases h
  case transport => split <;> first | exact owed_nil _ rfl | exact owed_same _ _ ho rfl rfl
  case tick =>
    unfold tickState
    split
    · exact owed_nil _ rfl
    · exact owed_map _ _ ho _ (grows_lapsed _) rfl rfl
  case channel =>
    refine owed_grows _ _ ho rfl fun p h => ⟨p, ?_, grows_refl p⟩
    simp only at h
    split at h
    · exact (List.mem_filter.mp h).1
    · exact h
  case password => exact owed_append _ _ ho _ (by simp) (fun _ => ⟨rfl, Or.inl rfl⟩) rfl rfl
  case request => exact owed_append _ _ ho _ (by simp) (by simp) rfl rfl
  case globalRequest =>
    refine owed_append _ _ ho _ (by simp) (fun hb => ?_) rfl rfl
    simp only at hb ⊢
    split at hb <;> simp_all
  case openRequest =>
    refine ⟨fun p h id k hpq => ?_, fun p h p' h' id k k' hpq hpq' => ?_, fun p h hb => ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at h ⊢
      rcases h with h | rfl
      · obtain ⟨x, hx, hxid⟩ := ho.opens p h id k hpq
        exact ⟨x, Or.inl hx, hxid⟩
      · simp only [Question.open.injEq] at hpq
        exact ⟨_, Or.inr rfl, hpq.1⟩
    · simp only [List.mem_append, List.mem_singleton] at h h'
      have fresh : ∀ p ∈ s.pending, ∀ k, p.question ≠ .open s.nextChannel k := by
        intro p hp k hpk
        obtain ⟨x, hx, hxid⟩ := ho.opens p hp _ k hpk
        have := hl.idsBelow x.localId
          (by unfold State.ids; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hx)))
        omega
      rcases h with h | rfl
      · rcases h' with h' | rfl
        · exact ho.openOnce p h p' h' id k k' hpq hpq'
        · simp only [Question.open.injEq] at hpq'
          exact absurd (hpq'.1 ▸ hpq) (fresh p h k)
      · rcases h' with h' | rfl
        · simp only [Question.open.injEq] at hpq
          exact absurd (hpq.1 ▸ hpq') (fresh p' h' k')
        · rfl
    · simp only [List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · exact ho.quiet p h hb
      · simp at hb
  case openAnswer p q kind accepted _ hpm hq hk _ _ =>
    refine ⟨fun e h id k hek => ?_, fun e h e' h' id k k' hek hek' => ?_, fun e h hb => ?_⟩
    · have he := List.mem_filter.mp h
      obtain ⟨x, hx, hxid⟩ := ho.opens e he.1 id k hek
      refine ⟨x, List.mem_filter.mpr ⟨hx, ?_⟩, hxid⟩
      have hne : id ≠ p.localId := by
        intro hid
        have := ho.openOnce e he.1 q hq.1 id k kind hek (hid ▸ hk)
        simp [this] at he
      simp [hxid, hne]
    · exact ho.openOnce e (List.mem_filter.mp h).1 e' (List.mem_filter.mp h').1 id k k' hek hek'
    · exact ho.quiet e (List.mem_filter.mp h).1 hb
  case reported =>
    exact owed_map _ _ ho _ (fun x => by split_ifs <;> simp [Pending.Grows]) rfl rfl
  case decision =>
    exact owed_map _ _ ho _ (fun x => by split_ifs <;> simp [Pending.Grows]) rfl rfl
  case refuseFirst =>
    exact owed_map _ _ ho _ (fun x => by split_ifs <;> simp [Pending.Grows]) rfl rfl
  case refuseAuthFirst =>
    exact owed_map _ _ ho _ (fun x => by split_ifs <;> simp [Pending.Grows]) rfl rfl
  all_goals first
    | exact owed_nil _ rfl
    | exact owed_same _ _ ho rfl rfl
    | exact owed_filter _ _ ho _ rfl rfl

theorem next_owes (s t : State) (ev ws ds) (h : Next s ev t ws ds) (hl : Live s) (ho : Owed s) :
    Owed t := by
  cases h
  case line => exact step_owes _ _ _ _ _ ‹_› hl ho
  case packet => exact step_owes _ _ _ _ _ ‹_› hl ho
  case command => exact step_owes _ _ _ _ _ ‹_› hl ho
  case discard => exact owed_same _ _ ho rfl rfl
  all_goals exact owed_nil _ rfl

/- RFC 4253 sections 7.1, 7.3 and 9: the key exchange bookkeeping every
   reachable state keeps. A re-exchange resumes an established service;
   during the exchange neither NEWKEYS has gone; once both have gone the
   exchange is over. -/
structure KexSound (t : Transport) : Prop where
  resume : t.resume.Established
  fresh : t.phase = .exchange → t.sentNewKeys = false ∧ t.receivedNewKeys = false
  pending : t.phase = .newKeys → ¬(t.sentNewKeys = true ∧ t.receivedNewKeys = true)

theorem initial_kex : KexSound initialTransport :=
  ⟨Or.inl rfl, by simp [initialTransport], by simp [initialTransport]⟩

theorem resume_not_newKeys (p : Phase) (h : p.Established) : p ≠ .newKeys := by
  rcases h with rfl | rfl | rfl <;> simp

theorem kex_transport (c : Config) (t u : Transport) (m o) (h : TransportStep c t m u o)
    (hk : KexSound t) : KexSound u := by
  obtain ⟨hr, hf, hp⟩ := hk
  cases h
  case algorithms hph _ _ =>
    refine ⟨?_, by simp, by simp⟩
    simp only
    split_ifs with ha
    · exact hr
    · exact hph.resolve_left ha
  case exchange _ _ hph _ _ _ _ =>
    refine ⟨hr, by simp [afterExchange], fun _ => ?_⟩
    have := hf hph
    simp [afterExchange, this.1]
  all_goals exact ⟨hr, by simp_all, by simp_all⟩

theorem kex_account (before after : Transport) (r : Bool) (o : List Output) (h : KexSound after) :
    KexSound (account before after r o) := ⟨h.resume, h.fresh, h.pending⟩

theorem step_kex (s t : State) (i es ds) (h : Step s i t es ds) (hk : KexSound s.transport) :
    KexSound t.transport := by
  cases h
  case transport ht _ =>
    split
    · exact ⟨(kex_transport _ _ _ _ _ ht hk).resume, by simp [terminated],
        by simp [terminated]⟩
    · exact kex_account _ _ _ _ (kex_transport _ _ _ _ _ ht hk)
  case version ht => exact kex_account _ _ _ _ (kex_transport _ _ _ _ _ ht hk)
  case receiveKeys =>
    have hr := hk.resume
    refine ⟨hr, fun he => ?_, fun hn hb => ?_⟩
    · simp only [account, resumeAfterKeys] at he
      split at he
      · exact absurd he (by rcases hr with h | h | h <;> simp [h])
      · simp at he
    · simp only [account, resumeAfterKeys] at hn hb
      split at hn
      · exact absurd hn (resume_not_newKeys _ hr)
      · simp_all
  case sendKeys =>
    have hr := hk.resume
    refine ⟨hr, fun he => ?_, fun hn hb => ?_⟩
    · simp only [account, resumeAfterKeys] at he
      split at he
      · exact absurd he (by rcases hr with h | h | h <;> simp [h])
      · simp at he
    · simp only [account, resumeAfterKeys] at hn hb
      split at hn
      · exact absurd hn (resume_not_newKeys _ hr)
      · simp_all
  case receiveSendKeys =>
    have hr := hk.resume
    refine ⟨hr, fun he => ?_, fun hn => ?_⟩
    · simp only [account] at he
      exact absurd he (by rcases hr with h | h | h <;> simp [h])
    · simp only [account] at hn
      exact absurd hn (resume_not_newKeys _ hr)
  case passwordAnswer =>
    refine ⟨hk.resume, ?_, ?_⟩ <;> simp only [account] <;> split_ifs <;> simp
  case tick =>
    unfold tickState
    split
    · exact ⟨hk.resume, by simp [terminated], by simp [terminated]⟩
    · exact hk
  case disconnect => exact ⟨hk.resume, by simp [terminated], by simp [terminated]⟩
  case passwordLimit => exact ⟨hk.resume, by simp [terminated], by simp [terminated]⟩
  case refuseAuthLimit => exact ⟨hk.resume, by simp [terminated], by simp [terminated]⟩
  case windowExceeded => exact ⟨hk.resume, by simp [terminated], by simp [terminated]⟩
  all_goals exact ⟨hk.resume, hk.fresh, hk.pending⟩

theorem next_kex (s t : State) (ev ws ds) (h : Next s ev t ws ds) (hk : KexSound s.transport) :
    KexSound t.transport := by
  cases h
  case line => exact step_kex _ _ _ _ _ ‹_› hk
  case packet => exact step_kex _ _ _ _ _ ‹_› hk
  case command => exact step_kex _ _ _ _ _ ‹_› hk
  case discard => exact ⟨hk.resume, hk.fresh, hk.pending⟩
  all_goals exact ⟨hk.resume, by simp [fail, terminated], by simp [fail, terminated]⟩

/- A closed connection takes no transition at all. -/
theorem next_live_source (s t : State) (ev ws ds) (h : Next s ev t ws ds) :
    s.transport.phase ≠ .closed := by
  intro hc
  cases h
  case line hp _ _ _ => simp_all
  case badLine hp _ _ _ => simp_all
  case packet => exact closed_stuck s hc ⟨_, _, _, _, ‹_›⟩
  case command => exact closed_stuck s hc ⟨_, _, _, _, ‹_›⟩
  all_goals simp_all

theorem next_command_step (s t : State) (i : Input) (ws ds) (h : Next s (.command i) t ws ds) :
    ∃ es, Step s i t es ds := by
  cases h
  exact ⟨_, ‹_›⟩

/- RFC 4254 sections 4 and 5.4: an answer removes the answered name. -/
theorem answer_removes (s t : State) (id : Nat) (o a)
    (h : Step s (.answer id) t o a) : ∀ q ∈ t.pending, q.id ≠ id := by
  cases h <;> simp [terminated]
  intro q _ hq _
  exact hq

theorem sorted_unique (l : List Pending) (hs : l.Pairwise (fun a b => a.id < b.id)) (a b : Pending)
    (ha : a ∈ l) (hb : b ∈ l) (h : a.id = b.id) : a = b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hs
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · have := hs.1 b hb; omega
    · have := hs.1 a ha; omega
    · exact ih hs.2 ha hb

/- Once the connection service runs, the phase is the service, a
   re-exchange that will resume it, or closed. -/
def Connected (s : State) : Prop :=
  s.transport.phase = .closed ∨ s.transport.phase = .connection ∨
    ((s.transport.phase = .exchange ∨ s.transport.phase = .newKeys) ∧
      s.transport.resume = .connection)

theorem transport_connected (c : Config) (t u : Transport) (m o) (h : TransportStep c t m u o)
    (hc : t.phase = .connection ∨ ((t.phase = .exchange ∨ t.phase = .newKeys) ∧
      t.resume = .connection)) :
    u.phase = .closed ∨ u.phase = .connection ∨
      ((u.phase = .exchange ∨ u.phase = .newKeys) ∧ u.resume = .connection) := by
  cases h
  case algorithms hp _ _ =>
    rcases hc with hc | ⟨hc | hc, _⟩
    · simp [hc]
    · rcases hp with hp | hp <;> simp_all [Phase.Established]
    · rcases hp with hp | hp <;> simp_all [Phase.Established]
  case exchange => simp_all [afterExchange]
  all_goals simp_all [Phase.Established]

theorem step_connected (s t : State) (i es ds) (h : Step s i t es ds) (hc : Connected s) :
    Connected t := by
  have hlive : s.transport.phase ≠ .closed := fun hp => closed_stuck s hp ⟨_, _, _, _, h⟩
  have hc' : s.transport.phase = .connection ∨ ((s.transport.phase = .exchange ∨
      s.transport.phase = .newKeys) ∧ s.transport.resume = .connection) := hc.resolve_left hlive
  cases h
  case transport ht _ =>
    split
    · exact Or.inl rfl
    · have := transport_connected _ _ _ _ _ ht hc'
      exact this
  case version ht =>
    have := transport_connected _ _ _ _ _ ht hc'
    exact this
  case receiveKeys hp _ =>
    right
    simp only [account, resumeAfterKeys]
    split <;> simp_all
  case sendKeys hp _ =>
    right
    simp only [account, resumeAfterKeys]
    split <;> simp_all
  case receiveSendKeys hp _ _ =>
    right
    simp only [account]
    simp_all
  case passwordAnswer hp _ _ _ _ => simp_all
  case tick =>
    unfold tickState
    split
    · exact Or.inl rfl
    · exact hc
  case disconnect => exact Or.inl rfl
  case passwordLimit => exact Or.inl rfl
  case refuseAuthLimit => exact Or.inl rfl
  case windowExceeded => exact Or.inl rfl
  all_goals exact hc

theorem next_connected (s t : State) (ev ws ds) (h : Next s ev t ws ds) (hc : Connected s) :
    Connected t := by
  cases h
  case line => exact step_connected _ _ _ _ _ ‹_› hc
  case packet => exact step_connected _ _ _ _ _ ‹_› hc
  case command => exact step_connected _ _ _ _ _ ‹_› hc
  case discard => exact hc
  all_goals exact Or.inl rfl

/- RFC 4253 section 7.3: while both NEWKEYS are not yet through, the phase
   stays at NEWKEYS with the peer's NEWKEYS kept, or the exchange ends. -/
theorem step_newKeys (s t : State) (i es ds) (h : Step s i t es ds)
    (hp : s.transport.phase = .newKeys) :
    t.transport.phase = .closed ∨
      (t.transport.phase = .newKeys ∧
        (s.transport.receivedNewKeys = true → t.transport.receivedNewKeys = true)) ∨
      t.transport.phase = s.transport.resume := by
  cases h
  case transport ht _ =>
    split
    · exact Or.inl rfl
    · cases ht <;> simp_all [account, Phase.Established]
  case version ht => cases ht <;> simp_all
  case receiveKeys =>
    simp only [account, resumeAfterKeys]
    split <;> simp_all
  case sendKeys =>
    simp only [account, resumeAfterKeys]
    split <;> simp_all
  case receiveSendKeys => exact Or.inr (Or.inr (by simp [account]))
  case tick =>
    unfold tickState
    split
    · exact Or.inl rfl
    · simp_all
  case disconnect => exact Or.inl rfl
  case passwordLimit => exact Or.inl rfl
  case refuseAuthLimit => exact Or.inl rfl
  case windowExceeded => exact Or.inl rfl
  case passwordIgnored => exact Or.inr (Or.inl ⟨by simp [account, hp], fun h => by simp [account, h]⟩)
  all_goals simp_all

theorem next_newKeys (s t : State) (ev ws ds) (h : Next s ev t ws ds)
    (hp : s.transport.phase = .newKeys) :
    t.transport.phase = .closed ∨
      (t.transport.phase = .newKeys ∧
        (s.transport.receivedNewKeys = true → t.transport.receivedNewKeys = true)) ∨
      t.transport.phase = s.transport.resume := by
  cases h
  case line => exact step_newKeys _ _ _ _ _ ‹_› hp
  case packet => exact step_newKeys _ _ _ _ _ ‹_› hp
  case command => exact step_newKeys _ _ _ _ _ ‹_› hp
  case discard => simp_all [account]
  all_goals exact Or.inl rfl

theorem sendKeys_resumes (s t : State) (es ds) (h : Step s .sendKeys t es ds)
    (hr : s.transport.receivedNewKeys = true) : t.transport.phase = s.transport.resume := by
  cases h
  simp [account, resumeAfterKeys, hr]

/- Runs of the machine. A run stops only once the connection is closed. -/
def Run (states : Nat → State) (events : Nat → Event) : Prop :=
  ∀ n, (∃ ws ds, Next (states n) (events n) (states (n + 1)) ws ds) ∨
    ((states n).transport.phase = .closed ∧ states (n + 1) = states n)

/- A command or engine step the state allows. -/
def Enabled (s : State) (i : Input) : Prop := ∃ t es ds, Step s i t es ds

/- Strong fairness of an engine step: one that is enabled again and again
   is eventually taken. The engine's scheduler owes this: it serves each
   owed answer, report, and NEWKEYS whenever it gets to run in a state that
   allows it, which a re-exchange may interrupt but not forever. -/
def StrongFair (states : Nat → State) (events : Nat → Event) (i : Input) : Prop :=
  ∀ start, (∀ N, ∃ n, N ≤ n ∧ Enabled (states n) i) → ∃ n, start ≤ n ∧ events n = .command i

/- The environment's clock: time passes every deadline, and the timer fires
   while the connection is open. -/
def Clock (states : Nat → State) (events : Nat → Event) : Prop :=
  ∀ D start, ∃ n, start ≤ n ∧ ((states n).transport.phase = .closed ∨
    ∃ now, D ≤ now ∧ events n = .command (.tick now))

/- RFC 4253 sections 7 and 7.3: during an exchange the server waits for the
   peer's ECDH_INIT and then for the peer's NEWKEYS. -/
def AwaitingPeer (s : State) : Prop :=
  s.transport.phase = .exchange ∨
    (s.transport.phase = .newKeys ∧ s.transport.receivedNewKeys = false)

/- The peer's side of a key exchange: "Key exchange ends by each side
   sending an SSH_MSG_NEWKEYS message" (RFC 4253 section 7.3). A peer that
   starts an exchange does not stall in it forever. This side cannot force
   that, just as it cannot force the peer's channel CLOSE. -/
def PeerFinishesExchange (states : Nat → State) : Prop :=
  ∀ start, ¬∀ n, start ≤ n → AwaitingPeer (states n)

theorem run_closed (states events) (run : Run states events) (n m : Nat) (h : n ≤ m)
    (hc : (states n).transport.phase = .closed) : (states m).transport.phase = .closed := by
  induction m, h using Nat.le_induction with
  | base => exact hc
  | succ m _ ih =>
    rcases run m with ⟨ws, ds, hn⟩ | ⟨_, he⟩
    · exact absurd ih (next_live_source _ _ _ _ _ hn)
    · rw [he]; exact ih

/- RFC 4253 sections 7.3 and 9: once the connection service runs, every key
   re-exchange finishes and the service resumes, or the connection closes.
   This side's NEWKEYS needs only the scheduler's fairness. -/
theorem connection_recurs (states events) (run : Run states events)
    (kex : ∀ n, KexSound (states n).transport) (start : Nat)
    (hc : ∀ n, start ≤ n → Connected (states n)) (peer : PeerFinishesExchange states)
    (fairKeys : StrongFair states events .sendKeys) :
    ∀ N, ∃ n, N ≤ n ∧ ((states n).transport.phase = .connection ∨
      (states n).transport.phase = .closed) := by
  intro N
  by_contra hno
  push Not at hno
  have inKex : ∀ n, max N start ≤ n → ((states n).transport.phase = .exchange ∨
      (states n).transport.phase = .newKeys) ∧ (states n).transport.resume = .connection := by
    intro n hn
    rcases hc n (by omega) with h | h | h
    · exact absurd h (hno n (by omega)).2
    · exact absurd h (hno n (by omega)).1
    · exact h
  obtain ⟨m, hm, hnot⟩ : ∃ m, max N start ≤ m ∧ ¬AwaitingPeer (states m) := by
    by_contra h
    push Not at h
    exact peer (max N start) h
  have hm' : (states m).transport.phase = .newKeys ∧ (states m).transport.receivedNewKeys = true := by
    simp only [AwaitingPeer, not_or, not_and, Bool.not_eq_false] at hnot
    rcases (inKex m hm).1 with h | h
    · exact absurd h hnot.1
    · exact ⟨h, hnot.2 h⟩
  have stay : ∀ n, m ≤ n → (states n).transport.phase = .newKeys ∧
      (states n).transport.receivedNewKeys = true := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hm'
    | succ n hn ih =>
      rcases run n with ⟨ws, ds, hnx⟩ | ⟨hcl, _⟩
      · rcases next_newKeys _ _ _ _ _ hnx ih.1 with h | ⟨h1, h2⟩ | h
        · exact absurd h (hno (n + 1) (by omega)).2
        · exact ⟨h1, h2 ih.2⟩
        · exact absurd (h.trans (inKex n (by omega)).2) (hno (n + 1) (by omega)).1
      · exact absurd hcl (hno n (by omega)).2
  have unsent : ∀ n, m ≤ n → (states n).transport.sentNewKeys = false := by
    intro n hn
    have := (kex n).pending (stay n hn).1
    cases h : (states n).transport.sentNewKeys
    · rfl
    · exact absurd ⟨h, (stay n hn).2⟩ this
  obtain ⟨n, hn, he⟩ := fairKeys m fun K => ⟨max K m, le_max_left _ _,
    _, _, _, Step.sendKeys _ (stay (max K m) (le_max_right _ _)).1 (unsent _ (le_max_right _ _))⟩
  rcases run n with ⟨ws, ds, hnx⟩ | ⟨hcl, _⟩
  · rw [he] at hnx
    obtain ⟨es, hs⟩ := next_command_step _ _ _ _ _ hnx
    have := sendKeys_resumes _ _ _ _ hs (stay n hn).2
    exact (hno (n + 1) (by omega)).1 (this.trans (inKex n (by omega)).2)
  · exact (hno n (by omega)).2 hcl

theorem exists_first (l : List Pending) (o : Owner) (q : Pending) (hq : q ∈ l) (ho : q.owner = o) :
    ∃ f ∈ l, f.owner = o ∧ f.id ≤ q.id ∧ ∀ p ∈ l, p.owner = o → f.id ≤ p.id := by
  suffices ∀ n (q : Pending), q.id = n → q ∈ l → q.owner = o →
      ∃ f ∈ l, f.owner = o ∧ f.id ≤ q.id ∧ ∀ p ∈ l, p.owner = o → f.id ≤ p.id from
    this _ q rfl hq ho
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q hn hq ho
    by_cases hmin : ∀ p ∈ l, p.owner = o → q.id ≤ p.id
    · exact ⟨q, hq, ho, le_rfl, hmin⟩
    · push Not at hmin
      obtain ⟨p, hp, hpo, hlt⟩ := hmin
      obtain ⟨f, hf, hfo, hfp, hfmin⟩ := ih p.id (by omega) p rfl hp hpo
      exact ⟨f, hf, hfo, by omega, hfmin⟩

theorem run_frame (states events) (run : Run states events) (n : Nat) :
    PendingFrame (states n) (states (n + 1)) := by
  rcases run n with ⟨ws, ds, h⟩ | ⟨_, h⟩
  · exact next_pending_frame _ _ _ _ _ h
  · rw [h]; exact frame_same _ _ le_rfl rfl

theorem run_next_mono (states events) (run : Run states events) (n m : Nat) (h : n ≤ m) :
    (states n).nextPending ≤ (states m).nextPending := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans (run_frame states events run m).1

/- A property of the entry with a given name that growth keeps holds from
   then on. -/
theorem run_persist (states events) (run : Run states events) (n0 x : Nat)
    (hx : x < (states n0).nextPending) (P : Pending → Prop)
    (hP : ∀ a b, a.Grows b → P a → P b)
    (h0 : ∀ p ∈ (states n0).pending, p.id = x → P p) :
    ∀ n, n0 ≤ n → ∀ p ∈ (states n).pending, p.id = x → P p := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h0
  | succ n hn ih =>
    intro p hp hid
    rcases (run_frame states events run n).2 p hp with ⟨p0, hp0, hg⟩ | hnew
    · exact hP p0 p hg (ih p0 hp0 (hg.1.trans hid))
    · have := run_next_mono states events run n0 n hn
      omega

theorem run_invariants (states events) (run : Run states events) (config : Config)
    (capacity window packet timeout authTimeout maxFailures : Nat)
    (h0 : states 0 = initialState config capacity window packet timeout authTimeout maxFailures) :
    ∀ n, Live (states n) ∧ KexSound (states n).transport := by
  intro n
  induction n with
  | zero => rw [h0]; exact ⟨initial_live config capacity window packet timeout authTimeout maxFailures, initial_kex⟩
  | succ n ih =>
    rcases run n with ⟨ws, ds, h⟩ | ⟨_, h⟩
    · exact ⟨next_live _ _ _ _ _ h ih.1, next_kex _ _ _ _ _ h ih.2⟩
    · rw [h]; exact ih

/- RFC 4253 section 9 and RFC 4252 section 5.1: the connection service is
   resumed only after it has started, so while the resumed service is the
   connection service the phase is that service, a re-exchange, or closed. -/
def ResumeSound (t : Transport) : Prop :=
  t.resume = .connection → t.phase = .connection ∨ t.phase = .exchange ∨
    t.phase = .newKeys ∨ t.phase = .closed

theorem initial_resume : ResumeSound initialTransport := by
  simp [ResumeSound, initialTransport]

theorem resume_transport (c : Config) (t u : Transport) (m o) (h : TransportStep c t m u o)
    (hr : ResumeSound t) : ResumeSound u := by
  unfold ResumeSound at hr ⊢
  intro hu
  cases h
  case algorithms => simp
  case exchange => simp [afterExchange]
  case version hp _ _ _ => have := hr hu; simp_all
  case service hp _ => have := hr hu; simp_all
  all_goals simp_all

theorem resume_step (s t : State) (i es ds) (h : Step s i t es ds)
    (hr : ResumeSound s.transport) : ResumeSound t.transport := by
  cases h
  case transport ht _ =>
    split
    · intro _; simp [terminated]
    · have := resume_transport _ _ _ _ _ ht hr; exact this
  case version ht => have := resume_transport _ _ _ _ _ ht hr; exact this
  case receiveKeys =>
    intro hu
    simp only [account, resumeAfterKeys] at hu ⊢
    split <;> simp_all
  case sendKeys =>
    intro hu
    simp only [account, resumeAfterKeys] at hu ⊢
    split <;> simp_all
  case receiveSendKeys =>
    intro hu
    simp only [account] at hu ⊢
    simp [hu]
  case passwordAnswer hp _ _ _ _ _ _ =>
    intro hu
    simp only [account] at hu ⊢
    have := hr hu
    simp_all
  case tick =>
    unfold tickState
    split
    · intro _; simp [terminated]
    · exact hr
  all_goals first
    | exact hr
    | (intro _; simp [terminated])

theorem resume_next (s t : State) (ev ws ds) (h : Next s ev t ws ds)
    (hr : ResumeSound s.transport) : ResumeSound t.transport := by
  cases h
  case line => exact resume_step _ _ _ _ _ ‹_› hr
  case packet => exact resume_step _ _ _ _ _ ‹_› hr
  case command => exact resume_step _ _ _ _ _ ‹_› hr
  case discard => exact hr
  all_goals (intro _; simp [fail, terminated])

/- The bookkeeping every state of a run keeps, besides `Live` and
   `KexSound`. -/
theorem run_owed (states events) (run : Run states events) (config : Config)
    (capacity window packet timeout authTimeout maxFailures : Nat)
    (h0 : states 0 = initialState config capacity window packet timeout authTimeout maxFailures) :
    ∀ n, Owed (states n) ∧ ResumeSound (states n).transport := by
  have inv := run_invariants states events run config capacity window packet timeout authTimeout
    maxFailures h0
  intro n
  induction n with
  | zero =>
    rw [h0]
    exact ⟨initial_owed config capacity window packet timeout authTimeout maxFailures,
      initial_resume⟩
  | succ n ih =>
    rcases run n with ⟨ws, ds, h⟩ | ⟨_, h⟩
    · exact ⟨next_owes _ _ _ _ _ h (inv n).1 ih.1, resume_next _ _ _ _ _ h ih.2⟩
    · rw [h]; exact ih

/- A higher service runs, or a re-exchange will resume it, or the
   connection is closed (RFC 4253 section 9). -/
def Serving (p : Phase) (s : State) : Prop :=
  s.transport.phase = .closed ∨ s.transport.phase = p ∨
    ((s.transport.phase = .exchange ∨ s.transport.phase = .newKeys) ∧ s.transport.resume = p)

theorem transport_serving (p : Phase) (hpa : p = .authentication ∨ p = .connection)
    (c : Config) (t u : Transport) (m o) (h : TransportStep c t m u o)
    (hc : t.phase = p ∨ ((t.phase = .exchange ∨ t.phase = .newKeys) ∧ t.resume = p)) :
    u.phase = .closed ∨ u.phase = p ∨
      ((u.phase = .exchange ∨ u.phase = .newKeys) ∧ u.resume = p) := by
  rcases hpa with rfl | rfl
  all_goals
    cases h
    case algorithms hp _ _ =>
      rcases hc with hc | ⟨hc | hc, _⟩
      · simp [hc]
      · rcases hp with hp | hp <;> simp_all [Phase.Established]
      · rcases hp with hp | hp <;> simp_all [Phase.Established]
    case exchange => simp_all [afterExchange]
    all_goals simp_all [Phase.Established]

/- RFC 4252 sections 5 and 5.1: while a password request is pending, the
   authentication service runs, a re-exchange will resume it, or the
   connection is closed; only a success, which drops every pending
   password, ends it. -/
theorem step_authing (s t : State) (i es ds) (h : Step s i t es ds)
    (hc : Serving .authentication s)
    (hw : ∃ p ∈ t.pending, p.question = .password) : Serving .authentication t := by
  have hlive : s.transport.phase ≠ .closed := fun hp => closed_stuck s hp ⟨_, _, _, _, h⟩
  have hc' := hc.resolve_left hlive
  cases h
  case transport ht _ =>
    split
    · exact Or.inl rfl
    · have := transport_serving _ (Or.inl rfl) _ _ _ _ _ ht hc'
      exact this
  case version ht =>
    have := transport_serving _ (Or.inl rfl) _ _ _ _ _ ht hc'
    exact this
  case receiveKeys hp _ =>
    right
    simp only [account, resumeAfterKeys]
    split <;> simp_all
  case sendKeys hp _ =>
    right
    simp only [account, resumeAfterKeys]
    split <;> simp_all
  case receiveSendKeys hp _ _ =>
    right
    simp only [account]
    simp_all
  case passwordAnswer q accepted hp _ _ _ _ _ _ =>
    cases accepted
    · right; left; simp [account]
    · obtain ⟨p, hp', hpw⟩ := hw
      simp [hpw] at hp'
  case tick =>
    unfold tickState
    split
    · exact Or.inl rfl
    · exact hc
  case disconnect => exact Or.inl rfl
  case passwordLimit => exact Or.inl rfl
  case refuseAuthLimit => exact Or.inl rfl
  case windowExceeded => exact Or.inl rfl
  all_goals exact hc

theorem next_authing (s t : State) (ev ws ds) (h : Next s ev t ws ds)
    (hc : Serving .authentication s)
    (hw : ∃ p ∈ t.pending, p.question = .password) : Serving .authentication t := by
  cases h
  case line => exact step_authing _ _ _ _ _ ‹_› hc hw
  case packet => exact step_authing _ _ _ _ _ ‹_› hc hw
  case command => exact step_authing _ _ _ _ _ ‹_› hc hw
  case discard => exact hc
  all_goals exact Or.inl rfl

/- RFC 4253 sections 7.3 and 9: once a higher service runs, every key
   re-exchange finishes and the service resumes, or the connection closes.
   This side's NEWKEYS needs only the scheduler's fairness. -/
theorem service_recurs (states events) (run : Run states events)
    (kex : ∀ n, KexSound (states n).transport) (start : Nat) (p : Phase)
    (hc : ∀ n, start ≤ n → Serving p (states n)) (peer : PeerFinishesExchange states)
    (fairKeys : StrongFair states events .sendKeys) :
    ∀ N, ∃ n, N ≤ n ∧ ((states n).transport.phase = p ∨
      (states n).transport.phase = .closed) := by
  intro N
  by_contra hno
  push Not at hno
  have inKex : ∀ n, max N start ≤ n → ((states n).transport.phase = .exchange ∨
      (states n).transport.phase = .newKeys) ∧ (states n).transport.resume = p := by
    intro n hn
    rcases hc n (by omega) with h | h | h
    · exact absurd h (hno n (by omega)).2
    · exact absurd h (hno n (by omega)).1
    · exact h
  obtain ⟨m, hm, hnot⟩ : ∃ m, max N start ≤ m ∧ ¬AwaitingPeer (states m) := by
    by_contra h
    push Not at h
    exact peer (max N start) h
  have hm' : (states m).transport.phase = .newKeys ∧ (states m).transport.receivedNewKeys = true := by
    simp only [AwaitingPeer, not_or, not_and, Bool.not_eq_false] at hnot
    rcases (inKex m hm).1 with h | h
    · exact absurd h hnot.1
    · exact ⟨h, hnot.2 h⟩
  have stay : ∀ n, m ≤ n → (states n).transport.phase = .newKeys ∧
      (states n).transport.receivedNewKeys = true := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hm'
    | succ n hn ih =>
      rcases run n with ⟨ws, ds, hnx⟩ | ⟨hcl, _⟩
      · rcases next_newKeys _ _ _ _ _ hnx ih.1 with h | ⟨h1, h2⟩ | h
        · exact absurd h (hno (n + 1) (by omega)).2
        · exact ⟨h1, h2 ih.2⟩
        · exact absurd (h.trans (inKex n (by omega)).2) (hno (n + 1) (by omega)).1
      · exact absurd hcl (hno n (by omega)).2
  have unsent : ∀ n, m ≤ n → (states n).transport.sentNewKeys = false := by
    intro n hn
    have := (kex n).pending (stay n hn).1
    cases h : (states n).transport.sentNewKeys
    · rfl
    · exact absurd ⟨h, (stay n hn).2⟩ this
  obtain ⟨n, hn, he⟩ := fairKeys m fun K => ⟨max K m, le_max_left _ _,
    _, _, _, Step.sendKeys _ (stay (max K m) (le_max_right _ _)).1 (unsent _ (le_max_right _ _))⟩
  rcases run n with ⟨ws, ds, hnx⟩ | ⟨hcl, _⟩
  · rw [he] at hnx
    obtain ⟨es, hs⟩ := next_command_step _ _ _ _ _ hnx
    have := sendKeys_resumes _ _ _ _ hs (stay n hn).2
    exact (hno (n + 1) (by omega)).1 (this.trans (inKex n (by omega)).2)
  · exact (hno n (by omega)).2 hcl

theorem repliedGlobal_owner (q : Pending) (h : q.repliedGlobal = true) : q.owner = .global := by
  unfold Pending.repliedGlobal at h
  cases hq : q.question <;> simp_all [Pending.owner, Question.owner]

/- RFC 4254 section 4: a refusal step taken while the first reply-wanted
   global request has refusals owed ahead of it releases one of them. -/
theorem refuse_lowers (s t : State) (es ds) (h : Step s .refuse t es ds)
    (hs : s.pending.Pairwise (fun a b => a.id < b.id))
    (hph : s.transport.phase ≠ .authentication)
    (p1 : Pending) (hp1 : p1 ∈ s.pending) (hrg : p1.repliedGlobal = true)
    (hfirst : ∀ old ∈ s.pending, old.owner = .global → p1.id ≤ old.id)
    (p2 : Pending) (hp2 : p2 ∈ t.pending) (hid : p2.id = p1.id) : p2.before < p1.before := by
  cases h
  case refuseFirst q hp hq hg hqf hb =>
    have h1 := hqf p1 hp1 hrg
    have h2 := hfirst q hq (repliedGlobal_owner q hg)
    have hqp : q = p1 := sorted_unique _ hs q p1 hq hp1 (by omega)
    subst hqp
    simp only [List.mem_map] at hp2
    obtain ⟨old, hold, rfl⟩ := hp2
    split_ifs at hid ⊢ with he
    · have : old = q := sorted_unique _ hs old q hold hq he
      subst this
      simp only
      omega
    · exact absurd hid he
  case refuseTrailing hnone _ => simp [hnone p1 hp1] at hrg
  all_goals simp_all

/- RFC 4252 section 5: a refusal step taken while the first pending
   password request has failures owed ahead of it sends one of them, or
   ends the connection at the attempt limit. -/
theorem refuse_lowers_auth (s t : State) (es ds) (h : Step s .refuse t es ds)
    (hs : s.pending.Pairwise (fun a b => a.id < b.id))
    (hph : s.transport.phase ≠ .connection)
    (p1 : Pending) (hp1 : FirstPending p1 s.pending) (hpw : p1.question = .password)
    (p2 : Pending) (hp2 : p2 ∈ t.pending) (hid : p2.id = p1.id) : p2.before < p1.before := by
  cases h
  case refuseAuthFirst q hp hq ho hb _ =>
    have hqp : q.id = p1.id := first_pending_unique q p1 _ hq hp1
      (by simp [Pending.owner, ho, hpw, Question.owner])
    have heq : q = p1 := sorted_unique _ hs q p1 hq.1 hp1.1 hqp
    subst heq
    simp only [List.mem_map] at hp2
    obtain ⟨old, hold, rfl⟩ := hp2
    split_ifs at hid ⊢ with he
    · have : old = q := sorted_unique _ hs old q hold hq.1 he
      subst this
      simp only
      omega
    · exact absurd hid he
  case refuseAuthTrailing hnone _ _ => exact absurd hpw (hnone p1 hp1.1)
  case refuseAuthLimit => simp [terminated] at hp2
  all_goals simp_all

theorem tick_result (s t : State) (now : Nat) (ws ds)
    (h : Next s (.command (.tick now)) t ws ds) : t = tickState s now := by
  obtain ⟨es, hs⟩ := next_command_step _ _ _ _ _ h
  cases hs
  rfl

theorem reported_result (s t : State) (x : Nat) (ws ds)
    (h : Next s (.command (.reported x)) t ws ds) :
    ∀ p ∈ t.pending, p.id = x → p.reported = true := by
  obtain ⟨es, hs⟩ := next_command_step _ _ _ _ _ h
  cases hs
  rename_i q _ _ _
  intro p hp hid
  simp only [List.mem_map] at hp
  obtain ⟨p0, _, rfl⟩ := hp
  split_ifs at hid ⊢ with he
  · rfl
  · exact absurd hid he

/- RFC 4254 section 4: the receiver of a global request "MUST respond
   appropriately", with REQUEST_SUCCESS or REQUEST_FAILURE when want reply
   is TRUE. Section 5.1: the recipient of CHANNEL_OPEN "responds with either
   SSH_MSG_CHANNEL_OPEN_CONFIRMATION or SSH_MSG_CHANNEL_OPEN_FAILURE".
   Section 5.4: "Otherwise, the recipient responds with either
   SSH_MSG_CHANNEL_SUCCESS, SSH_MSG_CHANNEL_FAILURE, or request-specific
   continuation messages." Every channel request, global request and
   direct-tcpip open that reaches the server is eventually answered (its
   pending entry leaves only with its reply, see `reply_never_dropped` and
   `answer_sent`) or the connection closes. Assumed: the clock passes
   deadlines, the peer finishes key exchanges it starts, and the engine's
   report, answer, refusal and NEWKEYS steps are strongly fair. Assumed
   nothing of the application: an application that never decides is
   refused at the deadline. -/
theorem pending_answered (states events) (run : Run states events) (config : Config)
    (capacity window packet timeout authTimeout maxFailures : Nat)
    (h0 : states 0 = initialState config capacity window packet timeout authTimeout maxFailures)
    (clock : Clock states events) (peer : PeerFinishesExchange states)
    (fairReported : ∀ x, StrongFair states events (.reported x))
    (fairAnswer : ∀ x, StrongFair states events (.answer x))
    (fairRefuse : StrongFair states events .refuse)
    (fairKeys : StrongFair states events .sendKeys)
    (start : Nat) (hconn : (states start).transport.phase = .connection)
    (q : Pending) (hq : q ∈ (states start).pending) (hnp : q.question ≠ .password) :
    ∃ n, start ≤ n ∧ ((states n).transport.phase = .closed ∨
      ∀ p ∈ (states n).pending, p.id ≠ q.id) := by
  have inv := run_invariants states events run config capacity window packet timeout authTimeout maxFailures h0
  have owe := run_owed states events run config capacity window packet timeout authTimeout maxFailures h0
  have conn : ∀ n, start ≤ n → Connected (states n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact Or.inr (Or.inl hconn)
    | succ n _ ih =>
      rcases run n with ⟨ws, ds, h⟩ | ⟨_, h⟩
      · exact next_connected _ _ _ _ _ h ih
      · rw [h]; exact ih
  have recurs := connection_recurs states events run (fun n => (inv n).2) start conn peer fairKeys
  by_contra hdone
  push Not at hdone
  have live : ∀ n, start ≤ n → (states n).transport.phase ≠ .closed := fun n hn => (hdone n hn).1
  have notAuth : ∀ n, start ≤ n → (states n).transport.phase ≠ .authentication := by
    intro n hn ha
    rcases conn n hn with h | h | ⟨h | h, _⟩ <;> rw [ha] at h <;> simp at h
  set o := q.owner with ho
  have hop : o ≠ .password := by
    intro h
    apply hnp
    cases hq' : q.question <;> simp_all [Pending.owner, Question.owner]
  have hqx : q.id < (states start).nextPending := (inv start).1.below q hq
  -- an entry of owner o that is first in its owner's order leaves the table
  have leaves : ∀ n0, start ≤ n0 → ∀ f ∈ (states n0).pending, f.owner = o →
      (∀ p ∈ (states n0).pending, p.owner = o → f.id ≤ p.id) →
      ∃ m, n0 ≤ m ∧ ∀ p ∈ (states m).pending, p.id ≠ f.id := by
    intro n0 hn0 f hf hfo hmin
    by_contra hstay
    push Not at hstay
    have hfx : f.id < (states n0).nextPending := (inv n0).1.below f hf
    have hfp : f.question ≠ .password := fun h =>
      hop (by rw [← hfo]; simp [Pending.owner, h, Question.owner])
    -- the entry keeps its question, reply flag, deadline and its place first in line
    have question := run_persist states events run n0 f.id hfx (fun p => p.question = f.question)
      (fun a b hg h => hg.2.1 ▸ h)
      (fun p hp hid => by rw [sorted_unique _ (inv n0).1.sorted p f hp hf hid])
    have wants := run_persist states events run n0 f.id hfx (fun p => p.wantReply = f.wantReply)
      (fun a b hg h => hg.2.2.1 ▸ h)
      (fun p hp hid => by rw [sorted_unique _ (inv n0).1.sorted p f hp hf hid])
    have deadline := run_persist states events run n0 f.id hfx (fun p => p.deadline = f.deadline)
      (fun a b hg h => hg.2.2.2.1 ▸ h)
      (fun p hp hid => by rw [sorted_unique _ (inv n0).1.sorted p f hp hf hid])
    have first : ∀ n, n0 ≤ n → ∀ p ∈ (states n).pending, p.owner = o → f.id ≤ p.id := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hmin
      | succ n hn ih =>
        intro p hp hpo
        rcases (run_frame states events run n).2 p hp with ⟨p0, hp0, hg⟩ | hnew
        · have : p0.owner = o := by simp only [Pending.owner, hg.2.1]; exact hpo
          rw [← hg.1]; exact ih p0 hp0 this
        · have := run_next_mono states events run n0 n hn
          omega
    have entry : ∀ n, n0 ≤ n → ∃ p ∈ (states n).pending, p.id = f.id := hstay
    -- reported
    obtain ⟨m1, hm1, rep⟩ : ∃ m1, n0 ≤ m1 ∧ ∀ p ∈ (states m1).pending, p.id = f.id →
        p.reported = true := by
      by_contra hno
      push Not at hno
      obtain ⟨m, hm, he⟩ := fairReported f.id n0 fun N => by
        obtain ⟨p, hp, hid, hrep⟩ := hno (max N n0) (le_max_right _ _)
        exact ⟨max N n0, le_max_left _ _, _, _, _, hid ▸
          Step.reported _ p (live _ (by omega)) hp (by simpa using hrep)⟩
      rcases run m with ⟨ws, ds, hn⟩ | ⟨hcl, _⟩
      · rw [he] at hn
        obtain ⟨p, hp, hid, hrep⟩ := hno (m + 1) (by omega)
        exact absurd (reported_result _ _ _ _ _ hn p hp hid) (by simpa using hrep)
      · exact live m (by omega) hcl
    have reported := run_persist states events run m1 f.id
      (lt_of_lt_of_le hfx (run_next_mono states events run n0 m1 hm1))
      (fun p => p.reported = true) (fun a b hg h => hg.2.2.2.2.1 h) rep
    -- answered, by the application or at the deadline
    obtain ⟨m2, hm2, tick⟩ := clock f.deadline m1
    rcases tick with hcl | ⟨now, hnow, he⟩
    · exact live m2 (by omega) hcl
    have ans : ∀ p ∈ (states (m2 + 1)).pending, p.id = f.id → p.answer.isSome = true := by
      rcases run m2 with ⟨ws, ds, hn⟩ | ⟨hcl, _⟩
      · rw [he] at hn
        have ht := tick_result _ _ _ _ _ hn
        intro p hp hid
        rw [ht] at hp
        unfold tickState at hp
        split at hp
        · simp [terminated] at hp
        · simp only [List.mem_map] at hp
          obtain ⟨p0, hp0, rfl⟩ := hp
          have hq0 := question m2 (by omega) p0 hp0 (by simpa [refuseLapsed] using
            (lapsed_keeps_place now p0).1 ▸ hid)
          have hd0 := deadline m2 (by omega) p0 hp0 (by simpa [refuseLapsed] using
            (lapsed_keeps_place now p0).1 ▸ hid)
          unfold refuseLapsed
          split_ifs with hl
          · rfl
          · cases ha : p0.answer
            · exfalso
              apply hl
              simp [Pending.lapsed, ha, hd0, hq0, hfp]
              omega
            · rfl
      · exact absurd hcl (live m2 (by omega))
    have answered := run_persist states events run (m2 + 1) f.id
      (lt_of_lt_of_le hfx (run_next_mono states events run n0 (m2 + 1) (by omega)))
      (fun p => p.answer.isSome = true) (fun a b hg h => hg.2.2.2.2.2.1 h) ans
    -- the refusals owed ahead of a global request all leave
    have zeroStays : ∀ m3, m2 + 1 ≤ m3 →
        (∀ p ∈ (states m3).pending, p.id = f.id → p.before = 0) →
        ∀ n, m3 ≤ n → ∀ p ∈ (states n).pending, p.id = f.id → p.before = 0 :=
      fun m3 hm3 h => run_persist states events run m3 f.id
        (lt_of_lt_of_le hfx (run_next_mono states events run n0 m3 (by omega)))
        (fun p => p.before = 0) (fun a b hg h => by have := hg.2.2.2.2.2.2; omega) h
    obtain ⟨m3, hm3, bz⟩ : ∃ m3, m2 + 1 ≤ m3 ∧
        ∀ n, m3 ≤ n → ∀ p ∈ (states n).pending, p.id = f.id → p.before = 0 := by
      suffices ∀ k n, m2 + 1 ≤ n → ∀ p ∈ (states n).pending, p.id = f.id → p.before = k →
          ∃ m3, n ≤ m3 ∧ ∀ p ∈ (states m3).pending, p.id = f.id → p.before = 0 by
        obtain ⟨p, hp, hid⟩ := entry (m2 + 1) (by omega)
        obtain ⟨m3, hm3, h⟩ := this _ (m2 + 1) le_rfl p hp hid rfl
        exact ⟨m3, hm3, zeroStays m3 hm3 h⟩
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro n hn p hp hid hk
        by_cases hreach : ∃ j, n ≤ j ∧ ∀ p' ∈ (states j).pending, p'.id = f.id → p'.before = 0
        · exact hreach
        push Not at hreach
        obtain ⟨p0, hp0, hid0, hb0⟩ := hreach n le_rfl
        obtain ⟨hwr, hkind⟩ := (owe n).1.quiet p0 hp0 (Nat.pos_of_ne_zero hb0)
        have hpq0 := question n (by omega) p0 hp0 hid0
        obtain ⟨g, hfg⟩ : ∃ g, f.question = .global g := by
          rcases hkind with h | ⟨g, h⟩
          · exact absurd (hpq0.symm.trans h) hfp
          · exact ⟨g, hpq0.symm.trans h⟩
        have hwf : f.wantReply = true := (wants n (by omega) p0 hp0 hid0).symm.trans hwr
        have hog : o = .global := by rw [← hfo]; simp [Pending.owner, hfg, Question.owner]
        have below : ∀ j, n ≤ j → ∀ p' ∈ (states j).pending, p'.id = f.id → p'.before ≤ k :=
          run_persist states events run n f.id
            (lt_of_lt_of_le hfx (run_next_mono states events run n0 n (by omega)))
            (fun p => p.before ≤ k) (fun a b hg h => le_trans hg.2.2.2.2.2.2 h)
            (fun p' hp' hid' => by
              rw [sorted_unique _ (inv n).1.sorted p' p hp' hp (hid'.trans hid.symm)]; omega)
        obtain ⟨m, hm, he⟩ := fairRefuse n fun N => by
          obtain ⟨j, hj, hph⟩ := recurs (max N n)
          rcases hph with hph | hcl
          · obtain ⟨p', hp', hid', hb'⟩ := hreach j (by omega)
            have hq' := question j (by omega) p' hp' hid'
            have hw' := (wants j (by omega) p' hp' hid').trans hwf
            refine ⟨j, by omega, _, _, _, Step.refuseFirst _ p' hph hp' ?_ ?_
              (Nat.pos_of_ne_zero hb')⟩
            · simp [Pending.repliedGlobal, hw', hq', hfg]
            · intro old hold hrg
              rw [hid']
              exact first j (by omega) old hold ((repliedGlobal_owner old hrg).trans hog.symm)
          · exact absurd hcl (live j (by omega))
        obtain ⟨p1, hp1, hid1, hb1⟩ := hreach m hm
        rcases run m with ⟨ws, ds, hnx⟩ | ⟨hcl, _⟩
        · rw [he] at hnx
          obtain ⟨es, hs⟩ := next_command_step _ _ _ _ _ hnx
          obtain ⟨p2, hp2, hid2⟩ := entry (m + 1) (by omega)
          have hq1 := question m (by omega) p1 hp1 hid1
          have hw1 := (wants m (by omega) p1 hp1 hid1).trans hwf
          have hlt := refuse_lowers _ _ _ _ hs (inv m).1.sorted (notAuth m (by omega)) p1 hp1
            (by simp [Pending.repliedGlobal, hw1, hq1, hfg])
            (fun old hold how => by rw [hid1]; exact first m (by omega) old hold (how.trans hog.symm))
            p2 hp2 (hid2.trans hid1.symm)
          have := below m hm p1 hp1 hid1
          obtain ⟨m3, hm3, h⟩ := ih p2.before (by omega) (m + 1) (by omega) p2 hp2 hid2 rfl
          exact ⟨m3, by omega, h⟩
        · exact absurd hcl (live m (by omega))
    -- the answer is enabled whenever the connection service runs
    obtain ⟨m, hm, he⟩ := fairAnswer f.id m3 fun N => by
      obtain ⟨n, hn, hph⟩ := recurs (max N m3)
      have hn' : m3 ≤ n := by omega
      rcases hph with hph | hcl
      · obtain ⟨p, hp, hid⟩ := entry n (by omega)
        have hpq := question n (by omega) p hp hid
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (answered n (by omega) p hp hid)
        have hfirst : FirstPending p (states n).pending := ⟨hp, fun old hold hown => by
          have : p.owner = o := by simp only [Pending.owner, hpq]; exact hfo
          rw [hid]; exact first n (by omega) old hold (hown.trans this)⟩
        have hrep := reported n (by omega) p hp hid
        refine ⟨n, by omega, ?_⟩
        cases hfq : f.question with
        | password => exact absurd hfq hfp
        | request cid r =>
          have hrq : p.question = .request cid r := hpq.trans hfq
          obtain ⟨⟨c, hc, hcid⟩, hall⟩ := (inv n).1.requests p hp cid r hrq
          exact ⟨_, _, _, hid ▸ Step.requestAnswer _ c p r b hph hc (hall c hc hcid) hfirst
            (hcid ▸ hrq) hrep hb⟩
        | «open» lid k =>
          have hoq : p.question = .open lid k := hpq.trans hfq
          obtain ⟨x, hx, hxid⟩ := (owe n).1.opens p hp lid k hoq
          exact ⟨_, _, _, hid ▸ Step.openAnswer _ x p k b hph hx hfirst (hxid ▸ hoq) hrep hb⟩
        | global g =>
          exact ⟨_, _, _, hid ▸ Step.globalAnswer _ p g b hph hfirst (hpq.trans hfq) hrep hb
            (bz n hn' p hp hid)⟩
      · exact absurd hcl (live n (by omega))
    rcases run m with ⟨ws, ds, hn⟩ | ⟨hcl, _⟩
    · rw [he] at hn
      obtain ⟨es, hs⟩ := next_command_step _ _ _ _ _ hn
      obtain ⟨p, hp, hid⟩ := entry (m + 1) (by omega)
      exact answer_removes _ _ _ _ _ hs p hp hid
    · exact live m (by omega) hcl
  -- the first entries of q's owner leave one by one until q does
  suffices ∀ k n (f : Pending), start ≤ n → f ∈ (states n).pending → f.owner = o →
      f.id ≤ q.id → (∀ p ∈ (states n).pending, p.owner = o → f.id ≤ p.id) →
      q.id - f.id = k → False by
    obtain ⟨f, hf, hfo, hfq, hfmin⟩ := exists_first _ o q hq rfl
    exact this _ start f le_rfl hf hfo hfq hfmin rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n f hn hf hfo hfq hfmin hk
    obtain ⟨m, hm, hgone⟩ := leaves n hn f hf hfo hfmin
    obtain ⟨pq, hpq, hpqid⟩ := (hdone m (by omega)).2
    have hqq := run_persist states events run start q.id hqx (fun p => p.question = q.question)
      (fun a b hg h => hg.2.1 ▸ h)
      (fun p hp hid => by rw [sorted_unique _ (inv start).1.sorted p q hp hq hid]) m (by omega)
      pq hpq hpqid
    have hpqo : pq.owner = o := by simp [Pending.owner, hqq, ho]
    obtain ⟨f', hf', hf'o, hf'q, hf'min⟩ := exists_first _ o pq hpq hpqo
    have hfx : f.id < (states n).nextPending := (inv n).1.below f hf
    -- every entry of the owner after f's departure comes after f
    have later : ∀ j, n ≤ j → ∀ p ∈ (states j).pending, p.owner = o → f.id ≤ p.id := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact hfmin
      | succ j hj ihj =>
        intro p hp hpo
        rcases (run_frame states events run j).2 p hp with ⟨p0, hp0, hg⟩ | hnew
        · have : p0.owner = o := by simp only [Pending.owner, hg.2.1]; exact hpo
          rw [← hg.1]; exact ihj p0 hp0 this
        · have := run_next_mono states events run n j hj
          omega
    have hne : f'.id ≠ f.id := hgone f' hf'
    have hlt : f.id < f'.id := lt_of_le_of_ne (later m hm f' hf' hf'o) (Ne.symm hne)
    exact ih (q.id - f'.id) (by rw [hpqid] at hf'q; omega) m f' (by omega) hf' hf'o
      (by rw [← hpqid]; exact hf'q) hf'min rfl

/- RFC 4252 section 5: "If the server rejects the authentication request,
   it MUST respond with SSH_MSG_USERAUTH_FAILURE", and a success is
   USERAUTH_SUCCESS. Every password request pending during authentication
   is eventually answered (its entry leaves with USERAUTH_SUCCESS or
   USERAUTH_FAILURE, see `password_reply_sent`) or the connection closes:
   at the attempt limit (section 4), at the authentication timeout, or
   when the application does not decide in time. Assumed: the clock passes
   deadlines, the peer finishes key exchanges it starts, and the engine's
   report, answer, refusal and NEWKEYS steps are strongly fair. -/
theorem password_answered (states events) (run : Run states events) (config : Config)
    (capacity window packet timeout authTimeout maxFailures : Nat)
    (h0 : states 0 = initialState config capacity window packet timeout authTimeout maxFailures)
    (clock : Clock states events) (peer : PeerFinishesExchange states)
    (fairReported : ∀ x, StrongFair states events (.reported x))
    (fairAnswer : ∀ x, StrongFair states events (.answer x))
    (fairRefuse : StrongFair states events .refuse)
    (fairKeys : StrongFair states events .sendKeys)
    (start : Nat) (hauth : (states start).transport.phase = .authentication)
    (q : Pending) (hq : q ∈ (states start).pending) (hpw : q.question = .password) :
    ∃ n, start ≤ n ∧ ((states n).transport.phase = .closed ∨
      ∀ p ∈ (states n).pending, p.id ≠ q.id) := by
  have inv := run_invariants states events run config capacity window packet timeout authTimeout maxFailures h0
  have owe := run_owed states events run config capacity window packet timeout authTimeout maxFailures h0
  by_contra hdone
  push Not at hdone
  have live : ∀ n, start ≤ n → (states n).transport.phase ≠ .closed := fun n hn => (hdone n hn).1
  have hqx : q.id < (states start).nextPending := (inv start).1.below q hq
  have qq := run_persist states events run start q.id hqx (fun p => p.question = q.question)
    (fun a b hg h => hg.2.1 ▸ h)
    (fun p hp hid => by rw [sorted_unique _ (inv start).1.sorted p q hp hq hid])
  have authing : ∀ n, start ≤ n → Serving .authentication (states n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact Or.inr (Or.inl hauth)
    | succ n hn ih =>
      rcases run n with ⟨ws, ds, h⟩ | ⟨_, h⟩
      · obtain ⟨p, hp, hid⟩ := (hdone (n + 1) (by omega)).2
        exact next_authing _ _ _ _ _ h ih ⟨p, hp, (qq (n + 1) (by omega) p hp hid).trans hpw⟩
      · rw [h]; exact ih
  have notConn : ∀ n, start ≤ n → (states n).transport.phase ≠ .connection := by
    intro n hn hc
    rcases authing n hn with h | h | ⟨h | h, _⟩ <;> rw [hc] at h <;> simp at h
  have unauth : ∀ n, start ≤ n → (states n).transport.authenticated = false := by
    intro n hn
    have hr := (owe n).2
    unfold ResumeSound at hr
    simp only [Transport.authenticated, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨notConn n hn, fun hres => ?_⟩
    rcases hr hres with h | h | h | h
    · exact notConn n hn h
    · rcases authing n hn with h' | h' | ⟨_, h'⟩
      · exact live n hn h'
      · rw [h] at h'; simp at h'
      · rw [hres] at h'; simp at h'
    · rcases authing n hn with h' | h' | ⟨_, h'⟩
      · exact live n hn h'
      · rw [h] at h'; simp at h'
      · rw [hres] at h'; simp at h'
    · exact live n hn h
  have recurs := service_recurs states events run (fun n => (inv n).2) start .authentication
    authing peer fairKeys
  -- the first pending password request leaves the table
  have leaves : ∀ n0, start ≤ n0 → ∀ f ∈ (states n0).pending, f.owner = .password →
      (∀ p ∈ (states n0).pending, p.owner = .password → f.id ≤ p.id) →
      ∃ m, n0 ≤ m ∧ ∀ p ∈ (states m).pending, p.id ≠ f.id := by
    intro n0 hn0 f hf hfo hmin
    by_contra hstay
    push Not at hstay
    have hfx : f.id < (states n0).nextPending := (inv n0).1.below f hf
    have hfp : f.question = .password := by
      cases h : f.question <;> simp_all [Pending.owner, Question.owner]
    have question := run_persist states events run n0 f.id hfx (fun p => p.question = f.question)
      (fun a b hg h => hg.2.1 ▸ h)
      (fun p hp hid => by rw [sorted_unique _ (inv n0).1.sorted p f hp hf hid])
    have deadline := run_persist states events run n0 f.id hfx (fun p => p.deadline = f.deadline)
      (fun a b hg h => hg.2.2.2.1 ▸ h)
      (fun p hp hid => by rw [sorted_unique _ (inv n0).1.sorted p f hp hf hid])
    have first : ∀ n, n0 ≤ n → ∀ p ∈ (states n).pending, p.owner = .password → f.id ≤ p.id := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hmin
      | succ n hn ih =>
        intro p hp hpo
        rcases (run_frame states events run n).2 p hp with ⟨p0, hp0, hg⟩ | hnew
        · have : p0.owner = .password := by simp only [Pending.owner, hg.2.1]; exact hpo
          rw [← hg.1]; exact ih p0 hp0 this
        · have := run_next_mono states events run n0 n hn
          omega
    have entry : ∀ n, n0 ≤ n → ∃ p ∈ (states n).pending, p.id = f.id := hstay
    have firstAt : ∀ n, n0 ≤ n → ∀ p ∈ (states n).pending, p.id = f.id →
        FirstPending p (states n).pending ∧ p.question = .password := by
      intro n hn p hp hid
      have hpq := (question n hn p hp hid).trans hfp
      refine ⟨⟨hp, fun old hold hown => ?_⟩, hpq⟩
      have : p.owner = .password := by simp [Pending.owner, hpq, Question.owner]
      rw [hid]; exact first n hn old hold (hown.trans this)
    -- reported
    obtain ⟨m1, hm1, rep⟩ : ∃ m1, n0 ≤ m1 ∧ ∀ p ∈ (states m1).pending, p.id = f.id →
        p.reported = true := by
      by_contra hno
      push Not at hno
      obtain ⟨m, hm, he⟩ := fairReported f.id n0 fun N => by
        obtain ⟨p, hp, hid, hrep⟩ := hno (max N n0) (le_max_right _ _)
        exact ⟨max N n0, le_max_left _ _, _, _, _, hid ▸
          Step.reported _ p (live _ (by omega)) hp (by simpa using hrep)⟩
      rcases run m with ⟨ws, ds, hn⟩ | ⟨hcl, _⟩
      · rw [he] at hn
        obtain ⟨p, hp, hid, hrep⟩ := hno (m + 1) (by omega)
        exact absurd (reported_result _ _ _ _ _ hn p hp hid) (by simpa using hrep)
      · exact live m (by omega) hcl
    have reported := run_persist states events run m1 f.id
      (lt_of_lt_of_le hfx (run_next_mono states events run n0 m1 hm1))
      (fun p => p.reported = true) (fun a b hg h => hg.2.2.2.2.1 h) rep
    -- answered by the application, or the deadline tick ends the connection
    obtain ⟨m2, hm2, tick⟩ := clock f.deadline m1
    rcases tick with hcl | ⟨now, hnow, he⟩
    · exact live m2 (by omega) hcl
    have ans : ∀ p ∈ (states (m2 + 1)).pending, p.id = f.id → p.answer.isSome = true := by
      rcases run m2 with ⟨ws, ds, hn⟩ | ⟨hcl, _⟩
      · rw [he] at hn
        have ht := tick_result _ _ _ _ _ hn
        intro p hp hid
        have hopen := live (m2 + 1) (by omega)
        rw [ht] at hp hopen
        unfold tickState at hp hopen
        split at hp
        · simp [terminated] at hp
        · rename_i hexp
          simp only [List.mem_map] at hp
          obtain ⟨p0, hp0, rfl⟩ := hp
          have hid0 : p0.id = f.id := by simpa [refuseLapsed] using (lapsed_keeps_place now p0).1 ▸ hid
          have hq0 := question m2 (by omega) p0 hp0 hid0
          have hd0 := deadline m2 (by omega) p0 hp0 hid0
          have hr0 : refuseLapsed now p0 = p0 := by simp [refuseLapsed, hq0, hfp]
          rw [hr0]
          cases ha : p0.answer
          · exfalso
            apply hexp
            simp only [authExpired, unauth m2 (by omega), Bool.not_false, Bool.true_and,
              Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
              beq_iff_eq]
            exact Or.inr ⟨p0, hp0, hq0.trans hfp, by simp [Pending.lapsed, ha, hd0]; omega⟩
          · rfl
      · exact absurd hcl (live m2 (by omega))
    have answered := run_persist states events run (m2 + 1) f.id
      (lt_of_lt_of_le hfx (run_next_mono states events run n0 (m2 + 1) (by omega)))
      (fun p => p.answer.isSome = true) (fun a b hg h => hg.2.2.2.2.2.1 h) ans
    -- the failures owed ahead of it all leave
    have zeroStays : ∀ m3, m2 + 1 ≤ m3 →
        (∀ p ∈ (states m3).pending, p.id = f.id → p.before = 0) →
        ∀ n, m3 ≤ n → ∀ p ∈ (states n).pending, p.id = f.id → p.before = 0 :=
      fun m3 hm3 h => run_persist states events run m3 f.id
        (lt_of_lt_of_le hfx (run_next_mono states events run n0 m3 (by omega)))
        (fun p => p.before = 0) (fun a b hg h => by have := hg.2.2.2.2.2.2; omega) h
    obtain ⟨m3, hm3, bz⟩ : ∃ m3, m2 + 1 ≤ m3 ∧
        ∀ n, m3 ≤ n → ∀ p ∈ (states n).pending, p.id = f.id → p.before = 0 := by
      suffices ∀ k n, m2 + 1 ≤ n → ∀ p ∈ (states n).pending, p.id = f.id → p.before = k →
          ∃ m3, n ≤ m3 ∧ ∀ p ∈ (states m3).pending, p.id = f.id → p.before = 0 by
        obtain ⟨p, hp, hid⟩ := entry (m2 + 1) (by omega)
        obtain ⟨m3, hm3, h⟩ := this _ (m2 + 1) le_rfl p hp hid rfl
        exact ⟨m3, hm3, zeroStays m3 hm3 h⟩
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro n hn p hp hid hk
        by_cases hreach : ∃ j, n ≤ j ∧ ∀ p' ∈ (states j).pending, p'.id = f.id → p'.before = 0
        · exact hreach
        push Not at hreach
        have below : ∀ j, n ≤ j → ∀ p' ∈ (states j).pending, p'.id = f.id → p'.before ≤ k :=
          run_persist states events run n f.id
            (lt_of_lt_of_le hfx (run_next_mono states events run n0 n (by omega)))
            (fun p => p.before ≤ k) (fun a b hg h => le_trans hg.2.2.2.2.2.2 h)
            (fun p' hp' hid' => by
              rw [sorted_unique _ (inv n).1.sorted p' p hp' hp (hid'.trans hid.symm)]; omega)
        obtain ⟨m, hm, he⟩ := fairRefuse n fun N => by
          obtain ⟨j, hj, hph⟩ := recurs (max N n)
          rcases hph with hph | hcl
          · obtain ⟨p', hp', hid', hb'⟩ := hreach j (by omega)
            obtain ⟨hf', hq'⟩ := firstAt j (by omega) p' hp' hid'
            refine ⟨j, by omega, ?_⟩
            by_cases hl : (states j).failures < (states j).maxFailures
            · exact ⟨_, _, _, Step.refuseAuthFirst _ p' hph hf' hq' (Nat.pos_of_ne_zero hb') hl⟩
            · exact ⟨_, _, _, Step.refuseAuthLimit _ [] hph
                (Or.inl ⟨p', hf', hq', Nat.pos_of_ne_zero hb'⟩) (by omega) (Or.inl rfl)⟩
          · exact absurd hcl (live j (by omega))
        obtain ⟨p1, hp1, hid1, hb1⟩ := hreach m hm
        rcases run m with ⟨ws, ds, hnx⟩ | ⟨hcl, _⟩
        · rw [he] at hnx
          obtain ⟨es, hs⟩ := next_command_step _ _ _ _ _ hnx
          obtain ⟨p2, hp2, hid2⟩ := entry (m + 1) (by omega)
          obtain ⟨hf1, hq1⟩ := firstAt m (by omega) p1 hp1 hid1
          have hlt := refuse_lowers_auth _ _ _ _ hs (inv m).1.sorted (notConn m (by omega)) p1 hf1
            hq1 p2 hp2 (hid2.trans hid1.symm)
          have := below m hm p1 hp1 hid1
          obtain ⟨m3, hm3, h⟩ := ih p2.before (by omega) (m + 1) (by omega) p2 hp2 hid2 rfl
          exact ⟨m3, by omega, h⟩
        · exact absurd hcl (live m (by omega))
    -- the answer is enabled whenever the authentication service runs
    obtain ⟨m, hm, he⟩ := fairAnswer f.id m3 fun N => by
      obtain ⟨n, hn, hph⟩ := recurs (max N m3)
      have hn' : m3 ≤ n := by omega
      rcases hph with hph | hcl
      · obtain ⟨p, hp, hid⟩ := entry n (by omega)
        obtain ⟨hfirst, hpq⟩ := firstAt n (by omega) p hp hid
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (answered n (by omega) p hp hid)
        have hrep := reported n (by omega) p hp hid
        have hz := bz n hn' p hp hid
        refine ⟨n, by omega, ?_⟩
        by_cases hl : b = true ∨ (states n).failures < (states n).maxFailures
        · exact ⟨_, _, _, hid ▸ Step.passwordAnswer _ p b hph hfirst hpq hrep hb hz hl⟩
        · have hbf : b = false := by simpa using (not_or.mp hl).1
          subst hbf
          exact ⟨_, _, _, hid ▸ Step.passwordLimit _ p [] hph hfirst hpq hrep hb hz
            (by have := (not_or.mp hl).2; omega) (Or.inl rfl)⟩
      · exact absurd hcl (live n (by omega))
    rcases run m with ⟨ws, ds, hn⟩ | ⟨hcl, _⟩
    · rw [he] at hn
      obtain ⟨es, hs⟩ := next_command_step _ _ _ _ _ hn
      obtain ⟨p, hp, hid⟩ := entry (m + 1) (by omega)
      exact answer_removes _ _ _ _ _ hs p hp hid
    · exact live m (by omega) hcl
  -- the password requests ahead of q leave one by one until q does
  suffices ∀ k n (f : Pending), start ≤ n → f ∈ (states n).pending → f.owner = .password →
      f.id ≤ q.id → (∀ p ∈ (states n).pending, p.owner = .password → f.id ≤ p.id) →
      q.id - f.id = k → False by
    obtain ⟨f, hf, hfo, hfq, hfmin⟩ := exists_first _ .password q hq
      (by simp [Pending.owner, hpw, Question.owner])
    exact this _ start f le_rfl hf hfo hfq hfmin rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n f hn hf hfo hfq hfmin hk
    obtain ⟨m, hm, hgone⟩ := leaves n hn f hf hfo hfmin
    obtain ⟨pq, hpq, hpqid⟩ := (hdone m (by omega)).2
    have hqq := qq m (by omega) pq hpq hpqid
    have hpqo : pq.owner = .password := by simp [Pending.owner, hqq, hpw, Question.owner]
    obtain ⟨f', hf', hf'o, hf'q, hf'min⟩ := exists_first _ .password pq hpq hpqo
    have later : ∀ j, n ≤ j → ∀ p ∈ (states j).pending, p.owner = .password → f.id ≤ p.id := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact hfmin
      | succ j hj ihj =>
        intro p hp hpo
        rcases (run_frame states events run j).2 p hp with ⟨p0, hp0, hg⟩ | hnew
        · have : p0.owner = .password := by simp only [Pending.owner, hg.2.1]; exact hpo
          rw [← hg.1]; exact ihj p0 hp0 this
        · have := run_next_mono states events run n j hj
          have hfx : f.id < (states n).nextPending := (inv n).1.below f hf
          omega
    have hne : f'.id ≠ f.id := hgone f' hf'
    have hlt : f.id < f'.id := lt_of_le_of_ne (later m hm f' hf' hf'o) (Ne.symm hne)
    exact ih (q.id - f'.id) (by rw [hpqid] at hf'q; omega) m f' (by omega) hf' hf'o
      (by rw [← hpqid]; exact hf'q) hf'min rfl

theorem emissions_messages (t : Transport) (outputs : List Output) :
    (emissions t outputs).map Emission.message = outputs := by
  apply List.ext_getElem
  · simp [emissions]
  · intro n h1 h2
    simp [emissions, emit]

theorem flush_has (pending : List Pending) (c : Channel) (p : Pending) (hp : p ∈ pending)
    (hr : p.repliedRequest c.localId = true) :
    Output.requestReply c.peer false ∈ flushReplies pending c := by
  exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, hr⟩, rfl⟩

/- RFC 4254 section 5.4: a reply-wanted channel request never leaves the
   pending table without its reply. If a step removes it and the connection
   stays open, that step sends a CHANNEL_SUCCESS or CHANNEL_FAILURE. -/
theorem reply_never_dropped (s t : State) (i es ds) (h : Step s i t es ds) (hl : Live s)
    (p : Pending) (hp : p ∈ s.pending) (hw : p.wantReply = true) (cid : Nat) (r : Request)
    (hq : p.question = .request cid r) (hgone : ∀ x ∈ t.pending, x.id ≠ p.id)
    (hopen : t.transport.phase ≠ .closed) :
    ∃ peer ok, Output.requestReply peer ok ∈ es.map Emission.message := by
  have hrep : ∀ c : Channel, c.localId = cid → p.repliedRequest c.localId = true := by
    intro c hc
    simp [Pending.repliedRequest, hw, hq, hc]
  have hown : ∀ c : Channel, p.owner = .channel c.localId → c.localId = cid := by
    intro c ho
    simp [Pending.owner, hq, Question.owner] at ho
    exact ho.symm

  obtain ⟨⟨c0, hc0, hc0id⟩, hall⟩ := hl.requests p hp cid r hq
  cases h
  case transport =>
    revert hopen hgone
    split
    · intros; simp_all [terminated]
    · intro h1 h2
      exact absurd rfl (h1 p hp)
  case tick now _ _ _ =>
    revert hopen hgone
    unfold tickState
    split
    · intros; simp_all [terminated]
    · intro h1 h2
      exact absurd (lapsed_keeps_place now p).1 (h1 _ (List.mem_map_of_mem hp))
  case reported =>
    refine absurd (List.mem_map_of_mem hp) (fun h => hgone _ h ?_)
    split_ifs <;> rfl
  case decision =>
    refine absurd (List.mem_map_of_mem hp) (fun h => hgone _ h ?_)
    split_ifs <;> rfl
  case refuseFirst =>
    refine absurd (List.mem_map_of_mem hp) (fun h => hgone _ h ?_)
    split_ifs <;> rfl
  case passwordAnswer q _ _ hqf hqp _ _ _ _ =>
    by_cases he : p.id = q.id
    · have := sorted_unique _ hl.sorted p q hp hqf.1 he
      rw [this, hqp] at hq
      simp at hq
    · exact absurd (List.mem_filter.mpr ⟨hp, by simp [he, hq]⟩) (fun h => hgone p h rfl)
  case openAnswer _ q _ _ _ _ hqf hqk _ _ =>
    by_cases he : p.id = q.id
    · have := sorted_unique _ hl.sorted p q hp hqf.1 he
      rw [this, hqk] at hq
      simp at hq
    · exact absurd (List.mem_filter.mpr ⟨hp, by simpa using he⟩) (fun h => hgone p h rfl)
  case globalAnswer q _ _ _ hqf hqg _ _ _ =>
    by_cases he : p.id = q.id
    · have := sorted_unique _ hl.sorted p q hp hqf.1 he
      rw [this, hqg] at hq
      simp at hq
    · exact absurd (List.mem_filter.mpr ⟨hp, by simpa using he⟩) (fun h => hgone p h rfl)
  case requestAnswer c q request proposed _ _ _ hqf _ _ _ =>
    by_cases he : p.id = q.id
    · have := sorted_unique _ hl.sorted p q hp hqf.1 he
      subst this
      refine ⟨c.peer, acceptRequest request c.started proposed, ?_⟩
      simp [hw, emit]
    · exact absurd (List.mem_filter.mpr ⟨hp, by simpa using he⟩) (fun h => hgone p h rfl)
  case channel c d m outputs received _ hc hstep _ =>
    cases hds : d.sentClose
    · simp only [hds] at hgone
      exact absurd hp (fun h => hgone p h rfl)
    · simp only [hds, ite_true, List.mem_filter] at hgone
      have hcid : c.localId = cid := by
        by_contra hne
        exact hgone p ⟨hp, by simp [Pending.owner, hq, Question.owner]; exact Ne.symm hne⟩ rfl
      have hcs : c.sentClose = false := hall c hc hcid
      refine ⟨c.peer, false, ?_⟩
      rw [emissions_messages]
      simp only [hcs, Bool.not_false, Bool.and_self, ite_true]
      exact List.mem_append_left _ (flush_has _ c p hp (hrep c hcid))
  case badWrite c _ _ d outputs _ hc _ _ _ =>
    simp only [List.mem_filter] at hgone
    have hcid : c.localId = cid := by
      by_contra hne
      exact hgone p ⟨hp, by simp [Pending.owner, hq, Question.owner]; exact Ne.symm hne⟩ rfl
    refine ⟨c.peer, false, ?_⟩
    rw [emissions_messages]
    exact List.mem_append_left _ (flush_has _ c p hp (hrep c hcid))
  case badExit c _ d outputs _ hc _ _ _ _ _ =>
    simp only [List.mem_filter] at hgone
    have hcid : c.localId = cid := by
      by_contra hne
      exact hgone p ⟨hp, by simp [Pending.owner, hq, Question.owner]; exact Ne.symm hne⟩ rfl
    refine ⟨c.peer, false, ?_⟩
    rw [emissions_messages]
    exact List.mem_append_left _ (flush_has _ c p hp (hrep c hcid))
  case requestLimit c _ _ _ d outputs _ hc _ _ _ _ =>
    simp only [List.mem_filter] at hgone
    have hcid : c.localId = cid := by
      by_contra hne
      exact hgone p ⟨hp, by simp [Pending.owner, hq, Question.owner]; exact Ne.symm hne⟩ rfl
    refine ⟨c.peer, false, ?_⟩
    rw [emissions_messages]
    exact List.mem_append_left _ (List.mem_append_left _ (flush_has _ c p hp (hrep c hcid)))
  case retire c _ hc ht _ =>
    have hcid : c.localId ≠ cid := fun he => by
      have := hall c hc he
      rw [ht.1] at this
      simp at this
    exact absurd rfl (hgone p (List.mem_filter.mpr ⟨hp, by
      simpa [Pending.owner, hq, Question.owner] using fun h => hcid h.symm⟩))
  case disconnect => simp [terminated] at hopen
  case passwordLimit => simp [terminated] at hopen
  case refuseAuthLimit => simp [terminated] at hopen
  case windowExceeded => simp [terminated] at hopen
  case refuseAuthFirst =>
    refine absurd (List.mem_map_of_mem hp) (fun h => hgone _ h ?_)
    split_ifs <;> rfl
  all_goals exact absurd hp (fun h => hgone p (by simp_all) rfl)

/- RFC 4254 section 4: a reply-wanted global request never leaves the
   pending table without its reply. If a step removes it and the
   connection stays open, that step sends REQUEST_SUCCESS or
   REQUEST_FAILURE. -/
theorem answer_sent (s t : State) (i es ds) (h : Step s i t es ds) (hl : Live s)
    (p : Pending) (hp : p ∈ s.pending) (hw : p.wantReply = true) (g : Global)
    (hq : p.question = .global g) (hgone : ∀ x ∈ t.pending, x.id ≠ p.id)
    (hopen : t.transport.phase ≠ .closed) :
    ∃ ok b, Output.globalReply ok b ∈ es.map Emission.message := by
  cases h
  case transport =>
    revert hopen hgone
    split
    · intros; simp_all [terminated]
    · intro h1 h2
      exact absurd rfl (h1 p hp)
  case tick now _ _ _ =>
    revert hopen hgone
    unfold tickState
    split
    · intros; simp_all [terminated]
    · intro h1 h2
      exact absurd (lapsed_keeps_place now p).1 (h1 _ (List.mem_map_of_mem hp))
  case reported =>
    refine absurd (List.mem_map_of_mem hp) (fun h => hgone _ h ?_)
    split_ifs <;> rfl
  case decision =>
    refine absurd (List.mem_map_of_mem hp) (fun h => hgone _ h ?_)
    split_ifs <;> rfl
  case refuseFirst =>
    refine absurd (List.mem_map_of_mem hp) (fun h => hgone _ h ?_)
    split_ifs <;> rfl
  case refuseAuthFirst =>
    refine absurd (List.mem_map_of_mem hp) (fun h => hgone _ h ?_)
    split_ifs <;> rfl
  case passwordAnswer q _ _ hqf hqp _ _ _ _ =>
    by_cases he : p.id = q.id
    · have := sorted_unique _ hl.sorted p q hp hqf.1 he
      rw [this, hqp] at hq
      simp at hq
    · exact absurd (List.mem_filter.mpr ⟨hp, by simp [he, hq]⟩) (fun h => hgone p h rfl)
  case openAnswer _ q _ _ _ _ hqf hqk _ _ =>
    by_cases he : p.id = q.id
    · have := sorted_unique _ hl.sorted p q hp hqf.1 he
      rw [this, hqk] at hq
      simp at hq
    · exact absurd (List.mem_filter.mpr ⟨hp, by simpa using he⟩) (fun h => hgone p h rfl)
  case requestAnswer c q request proposed _ _ _ hqf hqr _ _ =>
    by_cases he : p.id = q.id
    · have := sorted_unique _ hl.sorted p q hp hqf.1 he
      rw [this, hqr] at hq
      simp at hq
    · exact absurd (List.mem_filter.mpr ⟨hp, by simpa using he⟩) (fun h => hgone p h rfl)
  case globalAnswer q g' accepted _ hqf hqg _ _ _ =>
    by_cases he : p.id = q.id
    · have := sorted_unique _ hl.sorted p q hp hqf.1 he
      subst this
      simp only [hw, ite_true, List.map_cons, List.map_nil, emit, List.mem_singleton]
      unfold globalOutput
      split <;> exact ⟨_, _, rfl⟩
    · exact absurd (List.mem_filter.mpr ⟨hp, by simpa using he⟩) (fun h => hgone p h rfl)
  case channel c d m outputs received _ hc hstep _ =>
    cases hds : d.sentClose
    · simp only [hds] at hgone
      exact absurd hp (fun h => hgone p h rfl)
    · simp only [hds, ite_true, List.mem_filter] at hgone
      exact (hgone p ⟨hp, by simp [Pending.owner, hq, Question.owner]⟩ rfl).elim
  case retire =>
    exact (hgone p (List.mem_filter.mpr ⟨hp, by simp [Pending.owner, hq, Question.owner]⟩)
      rfl).elim
  case disconnect => simp [terminated] at hopen
  case passwordLimit => simp [terminated] at hopen
  case refuseAuthLimit => simp [terminated] at hopen
  case windowExceeded => simp [terminated] at hopen
  all_goals first
    | (simp only [List.mem_filter] at hgone
       exact (hgone p ⟨hp, by simp [Pending.owner, hq, Question.owner]⟩ rfl).elim)
    | exact absurd hp (fun h => hgone p (by simp_all) rfl)

/- RFC 4254 section 5.1: a direct-tcpip open never leaves the pending
   table unanswered. If a step removes it and the connection stays open,
   that step sends OPEN_FAILURE or admits the channel, which is then
   confirmed (`open_progress`). -/
theorem open_answer_sent (s t : State) (i es ds) (h : Step s i t es ds) (hl : Live s)
    (p : Pending) (hp : p ∈ s.pending) (lid : Nat) (k : OpenKind)
    (hq : p.question = .open lid k) (hgone : ∀ x ∈ t.pending, x.id ≠ p.id)
    (hopen : t.transport.phase ≠ .closed) :
    (∃ peer reason, Output.openFailure peer reason ∈ es.map Emission.message) ∨
      ∃ c ∈ t.channels, c.localId = lid := by
  cases h
  case transport =>
    revert hopen hgone
    split
    · intros; simp_all [terminated]
    · intro h1 h2
      exact absurd rfl (h1 p hp)
  case tick now _ _ _ =>
    revert hopen hgone
    unfold tickState
    split
    · intros; simp_all [terminated]
    · intro h1 h2
      exact absurd (lapsed_keeps_place now p).1 (h1 _ (List.mem_map_of_mem hp))
  case reported =>
    refine absurd (List.mem_map_of_mem hp) (fun h => hgone _ h ?_)
    split_ifs <;> rfl
  case decision =>
    refine absurd (List.mem_map_of_mem hp) (fun h => hgone _ h ?_)
    split_ifs <;> rfl
  case refuseFirst =>
    refine absurd (List.mem_map_of_mem hp) (fun h => hgone _ h ?_)
    split_ifs <;> rfl
  case refuseAuthFirst =>
    refine absurd (List.mem_map_of_mem hp) (fun h => hgone _ h ?_)
    split_ifs <;> rfl
  case passwordAnswer q _ _ hqf hqp _ _ _ _ =>
    by_cases he : p.id = q.id
    · have := sorted_unique _ hl.sorted p q hp hqf.1 he
      rw [this, hqp] at hq
      simp at hq
    · exact absurd (List.mem_filter.mpr ⟨hp, by simp [he, hq]⟩) (fun h => hgone p h rfl)
  case openAnswer x q kind accepted _ _ hqf hqk _ _ =>
    by_cases he : p.id = q.id
    · have := sorted_unique _ hl.sorted p q hp hqf.1 he
      subst this
      rw [hqk] at hq
      simp only [Question.open.injEq] at hq
      cases accepted
      · exact Or.inl ⟨x.peer, 1, by simp [emit]⟩
      · exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hq.1⟩
    · exact absurd (List.mem_filter.mpr ⟨hp, by simpa using he⟩) (fun h => hgone p h rfl)
  case requestAnswer c q request proposed _ _ _ hqf hqr _ _ =>
    by_cases he : p.id = q.id
    · have := sorted_unique _ hl.sorted p q hp hqf.1 he
      rw [this, hqr] at hq
      simp at hq
    · exact absurd (List.mem_filter.mpr ⟨hp, by simpa using he⟩) (fun h => hgone p h rfl)
  case globalAnswer q g' accepted _ hqf hqg _ _ _ =>
    by_cases he : p.id = q.id
    · have := sorted_unique _ hl.sorted p q hp hqf.1 he
      rw [this, hqg] at hq
      simp at hq
    · exact absurd (List.mem_filter.mpr ⟨hp, by simpa using he⟩) (fun h => hgone p h rfl)
  case channel c d m outputs received _ hc hstep _ =>
    cases hds : d.sentClose
    · simp only [hds] at hgone
      exact absurd hp (fun h => hgone p h rfl)
    · simp only [hds, ite_true, List.mem_filter] at hgone
      exact (hgone p ⟨hp, by simp [Pending.owner, hq, Question.owner]⟩ rfl).elim
  case retire =>
    exact (hgone p (List.mem_filter.mpr ⟨hp, by simp [Pending.owner, hq, Question.owner]⟩)
      rfl).elim
  case disconnect => simp [terminated] at hopen
  case passwordLimit => simp [terminated] at hopen
  case refuseAuthLimit => simp [terminated] at hopen
  case windowExceeded => simp [terminated] at hopen
  all_goals first
    | (simp only [List.mem_filter] at hgone
       exact (hgone p ⟨hp, by simp [Pending.owner, hq, Question.owner]⟩ rfl).elim)
    | exact absurd hp (fun h => hgone p (by simp_all) rfl)

/- RFC 4252 sections 5 and 5.1: a password request never leaves the
   pending table without an answer. If a step removes it and the
   connection stays open, that step sends USERAUTH_FAILURE or
   USERAUTH_SUCCESS: its own answer, or the success after which "any
   further authentication requests ... SHOULD be silently ignored". -/
theorem password_reply_sent (s t : State) (i es ds) (h : Step s i t es ds) (hl : Live s)
    (p : Pending) (hp : p ∈ s.pending) (hq : p.question = .password)
    (hgone : ∀ x ∈ t.pending, x.id ≠ p.id) (hopen : t.transport.phase ≠ .closed) :
    ∃ b, Output.authentication b ∈ es.map Emission.message := by
  cases h
  case transport =>
    revert hopen hgone
    split
    · intros; simp_all [terminated]
    · intro h1 h2
      exact absurd rfl (h1 p hp)
  case tick now _ _ _ =>
    revert hopen hgone
    unfold tickState
    split
    · intros; simp_all [terminated]
    · intro h1 h2
      exact absurd (lapsed_keeps_place now p).1 (h1 _ (List.mem_map_of_mem hp))
  case reported =>
    refine absurd (List.mem_map_of_mem hp) (fun h => hgone _ h ?_)
    split_ifs <;> rfl
  case decision =>
    refine absurd (List.mem_map_of_mem hp) (fun h => hgone _ h ?_)
    split_ifs <;> rfl
  case refuseFirst =>
    refine absurd (List.mem_map_of_mem hp) (fun h => hgone _ h ?_)
    split_ifs <;> rfl
  case refuseAuthFirst =>
    refine absurd (List.mem_map_of_mem hp) (fun h => hgone _ h ?_)
    split_ifs <;> rfl
  case passwordAnswer _ accepted _ _ _ _ _ _ _ => exact ⟨accepted, by simp [emit]⟩
  case openAnswer _ q _ _ _ _ hqf hqk _ _ =>
    by_cases he : p.id = q.id
    · have := sorted_unique _ hl.sorted p q hp hqf.1 he
      rw [this, hqk] at hq
      simp at hq
    · exact absurd (List.mem_filter.mpr ⟨hp, by simpa using he⟩) (fun h => hgone p h rfl)
  case requestAnswer c q request proposed _ _ _ hqf hqr _ _ =>
    by_cases he : p.id = q.id
    · have := sorted_unique _ hl.sorted p q hp hqf.1 he
      rw [this, hqr] at hq
      simp at hq
    · exact absurd (List.mem_filter.mpr ⟨hp, by simpa using he⟩) (fun h => hgone p h rfl)
  case globalAnswer q g' accepted _ hqf hqg _ _ _ =>
    by_cases he : p.id = q.id
    · have := sorted_unique _ hl.sorted p q hp hqf.1 he
      rw [this, hqg] at hq
      simp at hq
    · exact absurd (List.mem_filter.mpr ⟨hp, by simpa using he⟩) (fun h => hgone p h rfl)
  case channel c d m outputs received _ hc hstep _ =>
    cases hds : d.sentClose
    · simp only [hds] at hgone
      exact absurd hp (fun h => hgone p h rfl)
    · simp only [hds, ite_true, List.mem_filter] at hgone
      exact (hgone p ⟨hp, by simp [Pending.owner, hq, Question.owner]⟩ rfl).elim
  case retire =>
    exact (hgone p (List.mem_filter.mpr ⟨hp, by simp [Pending.owner, hq, Question.owner]⟩)
      rfl).elim
  case disconnect => simp [terminated] at hopen
  case passwordLimit => simp [terminated] at hopen
  case refuseAuthLimit => simp [terminated] at hopen
  case windowExceeded => simp [terminated] at hopen
  all_goals first
    | (simp only [List.mem_filter] at hgone
       exact (hgone p ⟨hp, by simp [Pending.owner, hq, Question.owner]⟩ rfl).elim)
    | exact absurd hp (fun h => hgone p (by simp_all) rfl)
end SshSpec
