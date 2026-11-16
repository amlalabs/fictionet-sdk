module
public import Mathlib.Tactic
@[expose] public section

namespace SshSpec

/- This is the server's decoded-message specification, independent of the
   implementation. RFC 4253 sections 4, 6, 7, 9, 10, 11 and RFC 4254
   sections 4, 5, 6 define the obligations below. Cryptographic primitives,
   byte decoding, and application policy are parameters, not proved facts.
   RFC 4252 sections 5 and 8 supply the password service boundary only.
   RFC 4254 sections 6.3 (X11 forwarding), 6.7 to 6.9 (window-change,
   xon-xoff, and signal notices), 6.10 (exit notifications, sent and
   received), and 7 (TCP/IP forwarding) are specified below.

   The transport negotiates one suite: curve25519-sha256 key exchange
   (RFC 8731), ssh-ed25519 host keys (RFC 8709), aes128-gcm@openssh.com,
   and hmac-sha2-256 (RFC 6668).

   Left out: SSH versions before 2.0; every other algorithm, among them
   those RFC 4253 lists as REQUIRED (3des-cbc in section 6.3, hmac-sha1 in
   section 6.4, ssh-dss in section 6.6) and diffie-hellman-group14-sha256,
   which RFC 9142 section 4 makes a MUST; arcfour, which RFC 8758 forbids;
   and compression other than "none". Terminal execution and terminal-mode
   interpretation are application policy. -/

/- RFC 4253 sections 6.4 and 7.1; RFC 4254 section 5.2. -/
def modulus : Nat := 2 ^ 32

/- RFC 4253 section 6.4: packet sequences wrap, including ignored packets;
   rekey never resets them. These are not channel byte acknowledgements. -/
def advance (sequence : Nat) : Nat := (sequence + 1) % modulus

/- RFC 4253 section 6.4. -/
theorem advance_bounded (sequence : Nat) : advance sequence < modulus := by
  exact Nat.mod_lt _ (by norm_num [modulus])

/- RFC 4253 section 4.2. Identification excludes its CR LF in the exchange
   hash. The peer may omit CR for compatibility; our sender must include it. -/
structure Identification where
  protocol : String
  software : List Nat
  comments : Option (List Nat)
  carriageReturn : Bool

/- RFC 4253 section 4.2. -/
def Identification.Valid (v : Identification) : Prop :=
  v.protocol = "2.0" ∧ v.software ≠ [] ∧
  (∀ b ∈ v.software, 33 ≤ b ∧ b ≤ 126 ∧ b ≠ 45) ∧
  (∀ text ∈ v.comments, ∀ b ∈ text, b ≠ 0 ∧ b ≠ 10 ∧ b ≠ 13 ∧ b < 256) ∧
  8 + v.software.length + (v.comments.map (fun s => s.length + 1)).getD 0 +
    (if v.carriageReturn then 2 else 1) ≤ 255

/- RFC 4253 sections 6 and 6.1. This predicate is for the original binary
   framing; the negotiated OpenSSH GCM framing is outside those RFCs. -/
structure Packet where
  payload : Nat
  padding : Nat
  block : Nat
  mac : Nat

/- RFC 4253 sections 6 and 6.1. Limits are receiver capabilities, not a
   prohibition on implementations agreeing to larger packets. -/
def Packet.Valid (p : Packet) (payloadLimit wireLimit : Nat) : Prop :=
  0 < p.payload ∧ p.payload ≤ payloadLimit ∧
  4 ≤ p.padding ∧ p.padding ≤ 255 ∧
  (5 + p.payload + p.padding) % max 8 p.block = 0 ∧
  max 16 p.block ≤ 5 + p.payload + p.padding ∧
  5 + p.payload + p.padding + p.mac ≤ wireLimit

/- RFC 4253 section 6.1. -/
def TransportLimits (payloadLimit wireLimit : Nat) : Prop :=
  32768 ≤ payloadLimit ∧ 35000 ≤ wireLimit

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

/- RFC 4253 section 7.1. These names describe the engine's supported subset;
   their cryptographic algorithms are specified in other documents. -/
def Offer.Agreed (o : Offer) : Prop :=
  "curve25519-sha256" ∈ o.kex ∧ "ssh-ed25519" ∈ o.host ∧
  "aes128-gcm@openssh.com" ∈ o.cipherCS ∧
  "aes128-gcm@openssh.com" ∈ o.cipherSC ∧
  "hmac-sha2-256" ∈ o.macCS ∧ "hmac-sha2-256" ∈ o.macSC ∧
  "none" ∈ o.compressionCS ∧ "none" ∈ o.compressionSC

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

/- RFC 4253 section 7.2: the first exchange hash is the immutable session
   identifier. Values here are byte strings supplied by the negotiated hash. -/
def sessionAfter (session : Option (List UInt8)) (hash : List UInt8) :
    Option (List UInt8) := some (session.getD hash)

/- RFC 4253 sections 7.2 and 9. -/
theorem session_preserved (session hash : List UInt8) :
    sessionAfter (some session) hash = some session := by rfl

/- RFC 4253 section 7.2. Encoded K is the SSH mpint including its length;
   H and session are raw hash outputs. The implemented keys fit one digest. -/
def keyMaterial (hash : List UInt8 → List UInt8) (encodedK h session : List UInt8)
    (label : UInt8) (length : Nat) : List UInt8 :=
  (hash (encodedK ++ h ++ [label] ++ session)).take length

/- RFC 4253 section 7.2: A/B are inbound/outbound IVs; C/D are keys for
   this server. Digest length and cryptographic correctness are obligations
   of the negotiated primitives, not assumptions hidden in these definitions. -/
def KeyDerivation (hash : List UInt8 → List UInt8) (k h session : List UInt8)
    (receiveIV sendIV receiveKey sendKey : List UInt8) : Prop :=
  receiveIV = keyMaterial hash k h session 65 12 ∧
  sendIV = keyMaterial hash k h session 66 12 ∧
  receiveKey = keyMaterial hash k h session 67 16 ∧
  sendKey = keyMaterial hash k h session 68 16

/- RFC 4253 sections 4.2, 7, 7.3, 9, 10; RFC 4252 section 5. These names
   are the engine's transport states; NEWKEYS is tracked in both directions. -/
inductive Phase where
  | version | algorithms | exchange | newKeys | service | authentication | connection | closed
  deriving DecidableEq

/- RFC 4253 section 9: a rekey resumes the same higher service. -/
def Phase.Established (p : Phase) : Prop :=
  p = .service ∨ p = .authentication ∨ p = .connection

/- RFC 4253 sections 7.1, 10 and 11.1. -/
inductive Error where
  | protocol | algorithm | crypto | window | channel | limit | timeout | service
  deriving DecidableEq

/- RFC 4253 sections 4.2, 7, 7.3, 10, 11; RFC 4252 section 5. An exchange
   input denotes successful completion of the negotiated crypto primitive.
   Failures enter through error; this does not assert that crypto succeeds. -/
inductive Message where
  | version (identification : Identification)
  | algorithms (offer : Offer)
  | exchange (hash : List UInt8)
  | newKeys
  | service (name : String)
  | authenticated (accepted : Bool)
  | ignore | debug | unimplemented
  | unknown | disconnect | sendDisconnect
  | error (reason : Error)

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
  | identification | algorithms | exchangeReply | newKeys | serviceAccept (name : String)
  | authentication (accepted : Bool)
  | unimplemented (sequence : Nat)
  | disconnect (reason : Error)
  | openConfirmation (peer localId window packet : Nat)
  | openFailure (peer reason : Nat)
  | channelOpen (localId window packet : Nat) (kind : OpenKind)
  | exit (peer : Nat) (exit : Exit)
  | globalReply (accepted : Bool) (bound : Option Nat)
  | data (peer bytes : Nat)
  | windowAdjust (peer bytes : Nat)
  | eof (peer : Nat)
  | close (peer : Nat)
  | requestReply (peer : Nat) (accepted : Bool)
  deriving DecidableEq

/- RFC 4254 sections 5.4, 6.2, 6.3.1, 6.4, 6.5, 6.7, 6.8 and 6.9. Request
   payloads are delivered unchanged to application policy; that policy owns
   terminal allocation, environment filtering and execution authorization.
   Window changes, flow control, signals, and exit notifications from the
   peer (sections 6.7 to 6.10) are notices. -/
inductive Request where
  | pty (terminal : String) (columns rows pixelWidth pixelHeight : Nat) (modes : List UInt8)
  | x11 (single : Bool) (protocol cookie : List UInt8) (screen : Nat)
  | env (name value : List UInt8)
  | shell
  | exec (command : List UInt8)
  | subsystem (name : String)
  | windowChange (columns rows pixelWidth pixelHeight : Nat)
  | signal (name : String)
  | xonXoff (clientCanDo : Bool)
  | exitStatus (status : Nat)
  | exitSignal (name : String) (coreDumped : Bool) (message language : List UInt8)
  | unsupported
  deriving DecidableEq

/- RFC 4254 sections 6.7, 6.8, 6.9 and 6.10: notices take no decision and
   get no reply. -/
def Request.notice : Request → Bool
  | .windowChange .. | .xonXoff _ | .signal _ | .exitStatus _ | .exitSignal .. => true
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
  | error (reason : Error)
  deriving DecidableEq

/- RFC 4253 sections 6.4 and 7.3: epochs distinguish old and new keys;
   every emitted packet is stamped with its outgoing epoch and sequence. -/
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

/- RFC 4253 sections 4.2, 6.2, 6.4 and 7.3: epoch zero denotes cleartext,
   compression and integrity initially none; both packet sequences start zero. -/
def initialTransport : Transport :=
  ⟨.version, .service, none, 0, 0, 0, false, false, false, 0, 0, false⟩

/- RFC 4253 sections 6.4 and 7.3. -/
structure Emission where
  message : Output
  epoch : Nat
  sequence : Option Nat

/- RFC 4253 section 6.4: identification is not a binary packet. -/
def emit (t : Transport) (o : Output) : Emission :=
  ⟨o, t.outgoing, if o = .identification then none else some t.sendSequence⟩

/- RFC 4253 section 6.4: each binary packet gets a successive sequence,
   including when a timer closes several channels at once. -/
def emissions (t : Transport) (outputs : List Output) : List Emission :=
  outputs.mapIdx (fun i o => emit { t with sendSequence := (t.sendSequence + i) % modulus } o)

/- RFC 4253 sections 7.3 and 9. Each direction switches independently. -/
def resumeAfterKeys (t : Transport) : Phase :=
  if t.sentNewKeys && t.receivedNewKeys then t.resume else .newKeys

/- RFC 4253 sections 7.1, 9 and 10. After KEXINIT, higher layer output is
   suspended until our NEWKEYS. This subset waits for both NEWKEYS. -/
inductive TransportStep : Transport → Message → Transport → List Output → Prop where
  | version (t v) (hp : t.phase = .version) (hs : t.sentIdentification = true) (hv : v.Valid) :
      TransportStep t (.version v) { t with phase := .algorithms } [.algorithms]
  | algorithms (t o) (hp : t.phase = .algorithms ∨ t.phase.Established) (ha : o.Agreed) :
      TransportStep t (.algorithms o) { t with
        phase := .exchange,
        resume := if t.phase = .algorithms then .service else t.phase,
        epoch := t.epoch + 1,
        sentNewKeys := false,
        receivedNewKeys := false,
        discardGuess := o.WrongGuess }
        (if t.phase = .algorithms then [] else [.algorithms])
  | noAlgorithms (t o) (hp : t.phase = .algorithms ∨ t.phase.Established) (ha : ¬o.Agreed) :
      TransportStep t (.algorithms o) { t with phase := .closed } [.disconnect .algorithm]
  | discard (t m) (hp : t.phase = .exchange) (hd : t.discardGuess = true)
      (hm : ∀ e, m ≠ .error e) (hv : ∀ v, m ≠ .version v)
      (ha : ∀ accepted, m ≠ .authenticated accepted) (hl : m ≠ .sendDisconnect) :
      TransportStep t m { t with discardGuess := false } []
  | exchange (t hash) (hp : t.phase = .exchange) (hd : t.discardGuess = false) :
      TransportStep t (.exchange hash) { t with
        phase := .newKeys,
        session := sessionAfter t.session hash } [.exchangeReply]
  | sendKeys (t) (hp : t.phase = .newKeys) (hs : t.sentNewKeys = false) :
      TransportStep t .newKeys { t with
        sentNewKeys := true,
        outgoing := t.epoch,
        phase := resumeAfterKeys { t with sentNewKeys := true } } [.newKeys]
  | receiveKeys (t) (hp : t.phase = .newKeys) (hr : t.receivedNewKeys = false) :
      TransportStep t .newKeys { t with
        receivedNewKeys := true,
        incoming := t.epoch,
        phase := resumeAfterKeys { t with receivedNewKeys := true } } []
  | service (t name) (hp : t.phase = .service) (hn : name = "ssh-userauth") :
      TransportStep t (.service name) { t with phase := .authentication } [.serviceAccept name]
  | rejectService (t name) (hp : t.phase = .service) (hn : name ≠ "ssh-userauth") :
      TransportStep t (.service name) { t with phase := .closed } [.disconnect .service]
  | authenticate (t accepted) (hp : t.phase = .authentication) :
      TransportStep t (.authenticated accepted)
        { t with phase := if accepted then .connection else .authentication }
        [.authentication accepted]
  | ignore (t m) (hp : t.phase ≠ .version) (hc : t.phase ≠ .closed)
      (hd : t.discardGuess = false)
      (hm : m = .ignore ∨ m = .debug ∨ m = .unimplemented) :
      TransportStep t m t []
  | unknown (t) (hp : t.phase ≠ .version) (hc : t.phase ≠ .closed)
      (hd : t.discardGuess = false) :
      TransportStep t .unknown t [.unimplemented t.receiveSequence]
  | disconnect (t) (hc : t.phase ≠ .closed) (hd : t.discardGuess = false) :
      TransportStep t .disconnect { t with phase := .closed } []
  | sendDisconnect (t) (hc : t.phase ≠ .closed) :
      TransportStep t .sendDisconnect { t with phase := .closed } [.disconnect .protocol]
  | error (t e) (hc : t.phase ≠ .closed) :
      TransportStep t (.error e) { t with phase := .closed } []

/- RFC 4253 section 11.1: a closed transport accepts no further messages. -/
theorem transport_closed_stuck (t : Transport) (h : t.phase = .closed) :
    ¬∃ m u outputs, TransportStep t m u outputs := by
  rintro ⟨m, u, outputs, hs⟩
  cases hs <;> simp_all [Phase.Established]

/- RFC 4253 section 11.1: only terminal states are stuck. A transport
   failure can terminate any live phase; successful progress needs fairness. -/
theorem transport_stuck_iff (t : Transport) :
    (¬∃ m u outputs, TransportStep t m u outputs) ↔ t.phase = .closed := by
  constructor
  · intro h
    by_contra hc
    exact h ⟨.error .protocol, _, [], TransportStep.error t .protocol hc⟩
  · exact transport_closed_stuck t

/- RFC 4253 section 7.3: NEWKEYS itself uses the previous outgoing keys. -/
theorem newKeys_uses_old_keys (t : Transport) : (emit t .newKeys).epoch = t.outgoing := by
  rfl

/- RFC 4253 section 7.3: receiving keys cannot change the sending keys. -/
theorem receiveKeys_preserves_outgoing (t : Transport) :
    ({ t with
      receivedNewKeys := true,
      incoming := t.epoch,
      phase := resumeAfterKeys { t with receivedNewKeys := true } } : Transport).outgoing =
        t.outgoing := by rfl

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
  emitted : Nat := 0
  received : Nat := 0
  delivered : Nat := 0

/- RFC 4254 sections 5.2 and 6.6. Segments retain extended-data tags;
   ordinary and extended data share exactly one receive window. -/
def bufferedBytes (c : Channel) : Nat := (c.buffered.map Prod.snd).sum

/- RFC 4254 sections 5.1 and 5.2. The 4096 capacities are engine storage
   choices, not RFC limits. Send includes unreserved peer window space. -/
def Channel.Valid (c : Channel) : Prop :=
  c.localId < modulus ∧ c.peer < modulus ∧
  c.send + c.queued < modulus ∧ c.receive < modulus ∧
  0 < c.packet ∧ c.packet < modulus ∧ 0 < c.receivePacket ∧ c.receivePacket ≤ 32755 ∧
  c.credit ≤ c.send ∧ c.queued + c.credit ≤ 4096 ∧
  c.receive + bufferedBytes c + c.adjust ≤ 4096

/- RFC 4254 section 5.3. Reset here is the application's abort, implemented
   by CLOSE, not an invented SSH RESET packet. -/
def Channel.Terminal (c : Channel) : Prop := c.sentClose = true ∧ c.receivedClose = true

/- RFC 4254 sections 5.2, 5.3 and 6.6: local commands and received packets
   are distinct. Emission is an observable step, not a reservation. -/
inductive ChannelMessage where
  | confirm
  | adjust (bytes : Nat)
  | data (bytes : Nat) (extended : Option Nat)
  | send (bytes : Nat)
  | emit (bytes : Nat)
  | writable (more : Nat)
  | read (more : Nat)
  | delivered (bytes : Nat)
  | deliverEof
  | consumed (bytes : Nat)
  | eof | sendEof | sendClose | close | reset
  | exit (exit : Exit) | sendExit
  deriving DecidableEq

/- RFC 4254 sections 5.1, 5.2, 5.3, 6.6. List segments are already
   decoded data; byte equality and codec acceptance are separate obligations.
   Preconditions are the safety rules, not implementation error recovery. -/
inductive ChannelStep : Channel → ChannelMessage → Channel → List Output → List Delivery → Prop where
  | confirm (c) (h : c.confirmed = false) (hc : c.sentClose = false) :
      ChannelStep c .confirm { c with confirmed := true }
        [.openConfirmation c.peer c.localId c.receive c.receivePacket] [.opened c.localId]
  | adjust (c bytes) (hc : c.sentClose = false) (h : c.send + c.queued + bytes < modulus) :
      ChannelStep c (.adjust bytes) { c with send := c.send + bytes } [] []
  | data (c bytes kind) (hc : c.sentClose = false) (he : c.receivedEof = false)
      (hw : bytes ≤ c.receive) (hp : bytes ≤ c.receivePacket)
      (hb : bufferedBytes c + bytes ≤ 4096) :
      ChannelStep c (.data bytes kind) { c with
        receive := c.receive - bytes,
        buffered := c.buffered ++ [(kind, bytes)],
        received := c.received + bytes } [] []
  | send (c bytes) (hc : c.sentClose = false) (he : c.sentEof = false)
      (hx : c.exited = false) (hw : bytes ≤ c.credit) (hs : bytes ≤ c.send) (hb : c.queued + bytes ≤ 4096) :
      ChannelStep c (.send bytes) { c with
        send := c.send - bytes,
        credit := c.credit - bytes,
        queued := c.queued + bytes } [] []
  | emit (c bytes) (hconfirm : c.confirmed = true) (hc : c.receivedClose = false)
      (he : c.sentEof = false) (hclose : c.sentClose = false)
      (hr : c.reset = false) (hn : 0 < bytes) (hw : bytes ≤ c.queued)
      (hp : bytes ≤ c.packet) (ht : bytes + 9 ≤ 32768) :
      ChannelStep c (.emit bytes) { c with
        queued := c.queued - bytes,
        emitted := c.emitted + bytes } [.data c.peer bytes] []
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
  | sendEof (c) (he : c.sentEof = false) (hc : c.sentClose = false)
      (hq : c.queued = 0) (hconfirm : c.confirmed = true) (hx : c.exit = none) :
      ChannelStep c .sendEof { c with
        sentEof := true,
        credit := 0 } [.eof c.peer] []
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
        adjust := 0,
        exit := none }
        (if c.sentClose then [] else [.close c.peer]) []
  | reset (c) (hc : ¬c.Terminal) (hr : c.reset = false) :
      ChannelStep c .reset { c with
        sentClose := true,
        reset := true,
        credit := 0,
        queued := 0,
        buffered := [],
        adjust := 0,
        exit := none }
        (if c.sentClose then [] else [.close c.peer]) [.closed c.localId]
  | exit (c e) (hs : c.session = true) (hc : c.sentClose = false) (hx : c.exited = false)
      (hv : e.Valid) :
      ChannelStep c (.exit e) { c with exit := some e, exited := true, credit := 0 } [] []
  | sendExit (c e) (he : c.exit = some e) (hq : c.queued = 0)
      (hconfirm : c.confirmed = true) (hc : c.sentClose = false) (hr : c.reset = false) :
      ChannelStep c .sendExit { c with exit := none } [.exit c.peer e] []

/- RFC 4254 section 5.2: window subtraction never wraps; extended data
   consumes precisely the same allowance as ordinary data. -/
theorem data_window (c d : Channel) (n : Nat) (kind : Option Nat) (o a)
    (h : ChannelStep c (.data n kind) d o a) :
    n ≤ c.receive ∧ n ≤ c.receivePacket ∧ d.receive + n = c.receive := by
  cases h
  simp only
  omega

/- RFC 4254 section 5.2: adjustment cannot overflow the uint32 window,
   including bytes reserved but not yet emitted. -/
theorem adjust_bounded (c d : Channel) (n : Nat) (o a)
    (h : ChannelStep c (.adjust n) d o a) : d.send + d.queued < modulus := by
  cases h
  simp only
  omega

/- RFC 4254 sections 5.2 and 5.3: no data is emitted without confirmation,
   beyond the peer packet allowance, or after a peer close or local reset. -/
theorem emission_safe (c d : Channel) (n : Nat) (o a)
    (h : ChannelStep c (.emit n) d o a) :
    c.confirmed = true ∧ c.receivedClose = false ∧ c.reset = false ∧
      c.sentEof = false ∧ c.sentClose = false ∧
      0 < n ∧ n ≤ c.queued ∧ n ≤ c.packet ∧ n + 9 ≤ 32768 := by
  cases h
  simp_all

/- RFC 4254 section 5.3: peer close requires our close unless already sent. -/
theorem close_handshake (c d : Channel) (o a)
    (h : ChannelStep c .close d o a) :
    d.Terminal ∧ o = (if c.sentClose then [] else [.close c.peer]) := by
  cases h
  simp [Channel.Terminal]

/- RFC 4254 section 5.3: EOF does not spend window or close either direction. -/
theorem eof_preserves_window (c d : Channel) (o a) (h : ChannelStep c .eof d o a) :
    d.send = c.send ∧ d.receive = c.receive ∧ d.sentClose = c.sentClose ∧
      d.receivedClose = c.receivedClose := by cases h; simp

/- RFC 4254 section 5.2: reserving outgoing data preserves the sum of
   unreserved and queued window bytes, without spending the window twice. -/
theorem send_reserves_window (c d : Channel) (n : Nat) (o a)
    (h : ChannelStep c (.send n) d o a) : d.send + d.queued = c.send + c.queued := by
  cases h
  simp only
  omega

/- RFC 4254 section 5.2: all channel transitions preserve both uint32 window
   bounds, packet limits, and the fixed receive/send storage budgets. -/
theorem channel_valid_preserved (c d : Channel) (m o a)
    (h : ChannelStep c m d o a) (hc : c.Valid) : d.Valid := by
  rcases hc with ⟨hlocal, hpeer, hsend, hreceive, hp, hpmax, hrp, hrpmax, hcredit, hqueue, hbuffer⟩
  cases h <;> simp_all [Channel.Valid, bufferedBytes, List.map_append, List.sum_append] <;> try omega
  split_ifs <;> simp_all <;> omega

/- RFC 4254 section 5.2: counters used for progress never go backwards. -/
theorem emitted_monotone (c d : Channel) (m o a)
    (h : ChannelStep c m d o a) : c.emitted ≤ d.emitted := by
  cases h <;> simp_all

/- RFC 4254 section 6.2: zero dimensions are ignored and character sizes
   take precedence over pixel sizes. This is an application obligation. -/
def terminalDimension (characters pixels previous : Nat) : Nat :=
  if characters ≠ 0 then characters else if pixels ≠ 0 then pixels else previous

/- RFC 4254 section 6.2. -/
theorem zero_dimensions_ignored (previous : Nat) :
    terminalDimension 0 0 previous = previous := by simp [terminalDimension]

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
   Global requests form one owner; each channel is its own owner. -/
inductive Owner where
  | password
  | global
  | channel (localId : Nat)
  deriving DecidableEq

/- Which application command answers a decision. -/
inductive Decision where
  | password | channel | global
  deriving DecidableEq

def Question.owner : Question → Owner
  | .password => .password
  | .request id _ | .open id _ => .channel id
  | .global _ => .global

def Question.decision : Question → Decision
  | .password => .password
  | .request _ _ | .open _ _ => .channel
  | .global _ => .global

/- RFC 4254 sections 4 and 5.4; RFC 4252 section 5. Pending names and
   deadlines are engine policy. Reply order is per owner, not global across
   channels. Bound is the port an accepted port-0 forward reports. Before
   counts the refusals owed to global requests that arrived ahead of this
   reply-wanted one without a decision; they leave before its reply. -/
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

/- RFC 4254 sections 5.1 and 5.2. These resource choices describe this
   engine subset, not universal SSH restrictions. Listeners are the
   (address, port) pairs the peer bound with tcpip-forward. Refusals are
   the REQUEST_FAILUREs owed after every pending reply-wanted global
   request: to unknown requests and to requests that found no room. -/
structure State where
  transport : Transport
  channels : List Channel
  proposed : List Proposed := []
  asking : List Asking := []
  listeners : List (List UInt8 × Nat) := []
  refusals : Nat := 0
  pending : List Pending
  capacity : Nat
  nextChannel : Nat
  nextPending : Nat
  receiveWindow : Nat
  receivePacket : Nat
  now : Nat
  timeout : Nat

/- RFC 4253 sections 4.2, 6.4; RFC 4254 section 5.2. Configuration
   selects bounded storage and a receive packet size, with no live channels. -/
def initialState (capacity window packet timeout : Nat) : State :=
  {
    transport := initialTransport,
    channels := [],
    pending := [],
    capacity,
    nextChannel := 0,
    nextPending := 0,
    receiveWindow := min window 4096,
    receivePacket := packet,
    now := 0,
    timeout }

/- RFC 4254 sections 5.1 and 5.2: active names are unique and bounded;
   RFC 4253 sections 7.3 and 10: connection service follows key installation.
   The monotone name supply is engine policy, stricter than permitted reuse. -/
def Invariant (s : State) : Prop :=
  s.channels.length + s.proposed.length + s.asking.length ≤ s.capacity ∧
  s.pending.length ≤ s.capacity ∧ s.listeners.length ≤ s.capacity ∧
  pendingBytes s.pending ≤ 35016 ∧
  s.channels.Pairwise (fun a b => a.localId ≠ b.localId ∧ a.peer ≠ b.peer) ∧
  s.pending.Pairwise (fun a b => a.id ≠ b.id) ∧
  (∀ c ∈ s.channels, c.Valid ∧ c.localId < s.nextChannel) ∧
  (∀ q ∈ s.pending, q.id < s.nextPending) ∧
  s.transport.receiveSequence < modulus ∧ s.transport.sendSequence < modulus ∧
  (s.transport.phase = .connection → s.transport.sentNewKeys = true ∧
    s.transport.receivedNewKeys = true)

/- RFC 4253 sections 4.2, 6.4; RFC 4254 section 5.1. The initial
   specification has an invariant-satisfying inhabitant for every capacity. -/
theorem initial_invariant (capacity window packet timeout : Nat) :
    Invariant (initialState capacity window packet timeout) := by
  simp [Invariant, initialState, initialTransport, pendingBytes, modulus]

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
    pending := [] }

/- RFC 4254 section 5.4: an unanswered decision past its deadline. -/
def Pending.lapsed (q : Pending) (now : Nat) : Bool :=
  q.answer.isNone && decide (q.deadline ≤ now)

/- RFC 4254 sections 4, 5.1 and 7: an unanswered open or global request
   is refused in its turn; nothing is closed for it. -/
def Pending.refusable (q : Pending) : Bool :=
  match q.question with
  | .global _ | .open _ _ => true
  | _ => false

def refuseLapsed (now : Nat) (q : Pending) : Pending :=
  if q.refusable && q.lapsed now then { q with reported := true, answer := some false } else q

/- RFC 4254 section 5.4: decision expiry is engine policy, implemented by
   closing the owner, not by sending a nonstandard timeout response. -/
def ownerExpired (pending : List Pending) (now : Nat) (owner : Owner) : Bool :=
  pending.any (fun q => q.owner == owner && !q.refusable && q.lapsed now)

/- RFC 4254 section 5.3: CLOSE is required unless already sent; a transport
   timeout emits no more channel messages. -/
def timeoutOutputs (s : State) (now : Nat) : List Output :=
  if ownerExpired s.pending now .password then [] else
  s.channels.filterMap (fun c =>
    if ownerExpired s.pending now (.channel c.localId) && !c.sentClose
    then some (.close c.peer) else none)

/- RFC 4253 section 11.1; RFC 4254 section 5.3: a timer services all
   expired owners in one tick; an authentication timeout ends the transport. -/
def tickState (s : State) (now : Nat) : State :=
  if ownerExpired s.pending now .password then terminated { s with now } else
  { s with
    now,
    transport := account s.transport s.transport false (timeoutOutputs s now),
    pending := (s.pending.filter (fun q => !ownerExpired s.pending now q.owner)).map
      (refuseLapsed now),
    channels := s.channels.map (fun c => if ownerExpired s.pending now (.channel c.localId) then { c with
      sentClose := true,
      reset := true,
      credit := 0,
      queued := 0,
      buffered := [],
      adjust := 0 } else c) }

/- RFC 4253 sections 4, 7, 10, 11; RFC 4254 sections 4, 5 and 6. Inputs
   distinguish network receive, application command, and output/delivery poll. -/
inductive Input where
  | transport (message : Message)
  | identification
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
  | error (reason : Error)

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

/- RFC 4254 section 5.1: a peer number names one channel at a time. -/
def State.peerFree (s : State) (peer : Nat) : Prop :=
  (∀ c ∈ s.channels, c.peer ≠ peer) ∧ ∀ p ∈ s.proposed, p.peer ≠ peer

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

/- RFC 4253 sections 6.4, 7.1, 7.3, 10 and 11.1; RFC 4254 sections 4, 5, 6.
   Invalid input is a protocol error, not permission to take an unsafe step.
   The explicit error input models parser, crypto, limit and state failures.
   Outputs are emitted atomically here; byte-level partial writes refine them.
   Application authentication success is only available through a queued answer.
   Timer closure output waits for service resumption across key exchange. -/
inductive Step : State → Input → State → List Emission → List Delivery → Prop where
  | identification (s) (hp : s.transport.phase = .version) (hs : s.transport.sentIdentification = false) :
      Step s .identification
        { s with transport := { s.transport with sentIdentification := true } }
        [emit s.transport .identification] []
  | transport (s t m outputs) (h : TransportStep s.transport m t outputs)
      (hm : (∀ b, m ≠ .authenticated b) ∧
        (m ≠ .newKeys ∨ (s.transport.phase = .exchange ∧ s.transport.discardGuess = true)))
      (hp : ∀ v, m ≠ .version v) :
      Step s (.transport m)
        (if t.phase = .closed then terminated { s with transport := account s.transport t true outputs }
         else { s with transport := account s.transport t true outputs })
        (emissions s.transport outputs)
        (if t.phase = .closed then [.disconnected] else [])
  | version (s v t outputs) (h : TransportStep s.transport (.version v) t outputs) :
      Step s (.transport (.version v))
        { s with transport := account s.transport t false outputs }
        (emissions s.transport outputs) []
  | receiveKeys (s) (hp : s.transport.phase = .newKeys)
      (hr : s.transport.receivedNewKeys = false) :
      Step s (.transport .newKeys) { s with
        transport := account s.transport { s.transport with
          receivedNewKeys := true,
          incoming := s.transport.epoch,
          phase := resumeAfterKeys { s.transport with receivedNewKeys := true } } true [] } [] []
  | sendKeys (s) (hp : s.transport.phase = .newKeys) (hs : s.transport.sentNewKeys = false) :
      Step s .sendKeys { s with
        transport := account s.transport { s.transport with
          sentNewKeys := true,
          outgoing := s.transport.epoch,
          phase := resumeAfterKeys { s.transport with sentNewKeys := true } } false [.newKeys] }
        [emit s.transport .newKeys] []
  | password (s bytes supported) (hp : s.transport.phase = .authentication)
      (hc : s.pending.length < s.capacity) (ht : 0 < s.timeout)
      (hb : bytes ≤ 32768 ∧ pendingBytes s.pending + bytes ≤ 35016)
      (hn : s.nextPending + 1 < 2 ^ 64) (hd : s.now + s.timeout < 2 ^ 64) :
      Step s (.password bytes supported) { s with
        transport := account s.transport s.transport true [],
        nextPending := s.nextPending + 1,
        pending := s.pending ++ [{
          id := s.nextPending,
          question := .password,
          wantReply := true,
          reported := !supported,
          answer := if supported then none else some false,
          deadline := s.now + s.timeout,
          bytes }] } [] []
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
  | passwordAnswer (s q accepted) (hp : s.transport.phase = .authentication)
      (hq : FirstPending q s.pending) (ho : q.question = .password)
      (hr : q.reported = true) (ha : q.answer = some accepted) :
      Step s (.answer q.id) { s with
        transport := account s.transport { s.transport with phase := if accepted then .connection else .authentication } false [.authentication accepted],
        pending := s.pending.filter (fun old => old.id ≠ q.id) }
        [emit s.transport (.authentication accepted)] []
  | «open» (s peer window packet bytes) (hp : s.transport.phase = .connection)
      (hc : s.used < s.capacity) (hn : s.nextChannel < modulus)
      (hw : window < modulus) (hpeer : peer < modulus) (hpacket : 0 < packet ∧ packet < modulus)
      (hu : s.peerFree peer)
      (hl : (openedChannel s peer window packet).Valid) :
      Step s (.«open» .session peer window packet bytes) { s with
        transport := account s.transport s.transport true [],
        channels := s.channels ++ [openedChannel s peer window packet],
        nextChannel := s.nextChannel + 1 }
        [] []
  | openRequest (s host port originator originatorPort peer window packet bytes)
      (hp : s.transport.phase = .connection)
      (hc : s.used < s.capacity) (hn : s.nextChannel < modulus)
      (hw : window < modulus) (hpeer : peer < modulus) (hpacket : 0 < packet ∧ packet < modulus)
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
  | rejectOpen (s kind peer window packet bytes)
      (hp : s.transport.phase = .connection)
      (hr : kind.acceptable = false ∨ s.capacity ≤ s.used ∨ modulus ≤ s.nextChannel ∨ packet = 0 ∨
        (kind ≠ .session ∧ (s.capacity ≤ s.pending.length ∨
          35016 < pendingBytes s.pending + bytes))) :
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
      (hw : window < modulus) (hpeer : peer < modulus) (hpacket : 0 < packet ∧ packet < modulus)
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
  | channel (s c d m outputs deliveries received)
      (hp : s.transport.phase = .connection) (hc : c ∈ s.channels)
      (h : ChannelStep c m d outputs deliveries)
      (hr : received = (match m with | .adjust _ | .data _ _ | .eof | .close => true | _ => false)) :
      Step s (.channel c.localId m) { s with
        transport := account s.transport s.transport received outputs,
        channels := replaceChannel s.channels d,
        pending := if d.sentClose then s.pending.filter (fun q => q.owner ≠ .channel c.localId) else s.pending }
        (emissions s.transport outputs) deliveries
  | badWrite (s c bytes d outputs deliveries)
      (hp : s.transport.phase = .connection) (hc : c ∈ s.channels)
      (hclose : c.sentClose = false) (hbad : c.credit < bytes ∨ c.sentEof = true ∨ c.exited = true)
      (hr : ChannelStep c .reset d outputs deliveries) :
      Step s (.channel c.localId (.send bytes)) { s with
        transport := account s.transport s.transport false outputs,
        channels := replaceChannel s.channels d,
        pending := s.pending.filter (fun q => q.owner ≠ .channel c.localId) }
        (emissions s.transport outputs) deliveries
  | badExit (s c e d outputs deliveries)
      (hp : s.transport.phase = .connection) (hc : c ∈ s.channels) (hs : c.session = true)
      (hclose : c.sentClose = false) (hx : c.exited = false) (hbad : ¬e.Valid)
      (hr : ChannelStep c .reset d outputs deliveries) :
      Step s (.channel c.localId (.exit e)) { s with
        transport := account s.transport s.transport false outputs,
        channels := replaceChannel s.channels d,
        pending := s.pending.filter (fun q => q.owner ≠ .channel c.localId) }
        (emissions s.transport outputs) deliveries
  | requestLimit (s c request reply bytes d outputs deliveries)
      (hp : s.transport.phase = .connection) (hc : c ∈ s.channels)
      (hclose : c.sentClose = false)
      (hlimit : s.capacity ≤ s.pending.length ∨ 35016 < pendingBytes s.pending + bytes ∨
        2 ^ 64 ≤ s.nextPending + 1 ∨ 2 ^ 64 ≤ s.now + s.timeout)
      (hr : ChannelStep c .reset d outputs deliveries) :
      Step s (.request c.localId request reply bytes) { s with
        transport := account s.transport s.transport true outputs,
        channels := replaceChannel s.channels d,
        pending := s.pending.filter (fun q => q.owner ≠ .channel c.localId) }
        (emissions s.transport outputs) deliveries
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
      (hfull : request.known = false ∨ s.capacity ≤ s.pending.length ∨
        35016 < pendingBytes s.pending + bytes ∨ 2 ^ 64 ≤ s.nextPending + 1 ∨
        2 ^ 64 ≤ s.now + s.timeout) :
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
  | tick (s now) (hp : s.transport.phase = .authentication ∨ s.transport.phase = .connection)
      (ht : s.now ≤ now) (hb : now < 2 ^ 64) :
      Step s (.tick now) (tickState s now)
        (emissions s.transport (timeoutOutputs s now))
        (if ownerExpired s.pending now .password then [.error .timeout] else
          s.channels.filterMap (fun c =>
            if ownerExpired s.pending now (.channel c.localId) && !c.reset
            then some (.closed c.localId) else none))
  | retire (s c) (hp : s.transport.phase = .connection) (hc : c ∈ s.channels)
      (ht : c.Terminal) (hb : c.buffered = []) :
      Step s (.retire c.localId) { s with
        channels := s.channels.filter (fun old => old.localId ≠ c.localId),
        pending := s.pending.filter (fun q => q.owner ≠ .channel c.localId) }
        [] (if c.reset then [] else [.closed c.localId])
  | error (s e) (hp : s.transport.phase ≠ .closed) :
      Step s (.error e) (terminated s) [] [.error e]

/- RFC 4253 section 11.1: complete machine also has exactly terminal stuck
   states. Error is an environmental failure, not a successful protocol step. -/
theorem stuck_iff (s : State) :
    (¬∃ i t o a, Step s i t o a) ↔ s.transport.phase = .closed := by
  constructor
  · intro h
    by_contra hp
    exact h ⟨.error .protocol, _, [], [.error .protocol], Step.error s .protocol hp⟩
  · intro hp
    rintro ⟨i, t, o, a, h⟩
    cases h <;> try simp_all
    · exact transport_closed_stuck _ hp ⟨_, _, _, by assumption⟩
    · exact transport_closed_stuck _ hp ⟨_, _, _, by assumption⟩

/- RFC 4254 sections 5.2 and 5.3. A run records actual channel transitions;
   terminal stuttering is permitted only to describe finite runs as streams. -/
def ChannelRun (states : Nat → Channel) (events : Nat → ChannelMessage) : Prop :=
  ∀ n, (∃ o a, ChannelStep (states n) (events n) (states (n + 1)) o a) ∨
    ((states n).Terminal ∧ states (n + 1) = states n)

/- RFC 4253 section 11.1 and RFC 4254 section 5.3: terminal stuttering
   represents no more I/O, not a transition accepting input after close. -/
def Run (states : Nat → State) (events : Nat → Input) : Prop :=
  ∀ n, (∃ o a, Step (states n) (events n) (states (n + 1)) o a) ∨
    ((states n).transport.phase = .closed ∧ states (n + 1) = states n)

/- RFC 4254 sections 5.2 and 5.3. SSH promises no per-byte acknowledgements.
   A queued prefix is resolved when emitted or aborted/closed by the peer. -/
def PrefixResolved (c : Channel) (target : Nat) : Prop :=
  target ≤ c.emitted ∨ c.reset = true ∨ c.receivedClose = true

/- RFC 4254 section 5.2: fairness needed for queued data. If the prefix
   stays unresolved forever, the output scheduler eventually selects a
   positive data emission. Confirmation, transport output draining and rekey
   completion are necessary environment assumptions for this fairness. -/
def OutputFair (states : Nat → Channel) (events : Nat → ChannelMessage) (target : Nat) : Prop :=
  ∀ start, (∀ n, start ≤ n → ¬PrefixResolved (states n) target) →
    ∃ n bytes, start ≤ n ∧ events n = .emit bytes ∧ 0 < bytes

/- RFC 4254 section 5.2: along a run, cumulative emitted bytes are monotone. -/
theorem run_emitted_monotone (states events) (run : ChannelRun states events)
    (i j : Nat) (h : i ≤ j) : (states i).emitted ≤ (states j).emitted := by
  apply monotone_nat_of_le_succ (fun n => ?_) h
  rcases run n with ⟨o, a, hs⟩ | ⟨_, hs⟩
  · exact emitted_monotone _ _ _ _ _ hs
  · rw [hs]

/- RFC 4254 sections 5.2 and 5.3: finite pending work plus fair output
   implies eventual prefix emission or abort. No peer window-adjust fairness
   is needed for bytes already reserved from the advertised window. -/
theorem queued_prefix_progress (states events) (run : ChannelRun states events)
    (target : Nat) (fair : OutputFair states events target) (start : Nat) :
    ∃ n, start ≤ n ∧ PrefixResolved (states n) target := by
  classical
  suffices ∀ k start, target - (states start).emitted = k →
      ∃ n, start ≤ n ∧ PrefixResolved (states n) target from this _ start rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro start hk
    by_contra hdone
    have unresolved : ∀ n, start ≤ n → ¬PrefixResolved (states n) target := by
      intro n hn hp
      exact hdone ⟨n, hn, hp⟩
    obtain ⟨n, bytes, hn, he, hb⟩ := fair start unresolved
    have hm := run_emitted_monotone states events run start n hn
    have htarget : (states n).emitted < target := by
      have := unresolved n hn
      simp only [PrefixResolved, not_or, not_le] at this
      exact this.1
    have hnext : (states n).emitted + bytes = (states (n + 1)).emitted := by
      rcases run n with ⟨o, a, hs⟩ | ⟨ht, _⟩
      · rw [he] at hs
        have hem : ∀ c d o a, ChannelStep c (.emit bytes) d o a →
            c.emitted + bytes = d.emitted := by
          intro c d o a h
          cases h
          rfl
        exact hem _ _ _ _ hs
      · exact False.elim ((unresolved n hn) (Or.inr (Or.inr ht.2)))
    obtain ⟨finish, hf, hp⟩ := ih (target - (states (n + 1)).emitted) (by omega) (n + 1) rfl
    exact hdone ⟨finish, by omega, hp⟩

/- RFC 4254 sections 4 and 5.4: outstanding reply-wanted requests are
   resolved by their actual reply event or by channel/transport termination. -/
def RequestResolved (s : State) (q : Pending) : Prop :=
  s.transport.phase = .closed ∨
  (∃ id, q.owner = .channel id ∧ ∀ c ∈ s.channels, c.localId = id → c.sentClose = true) ∨
  ∀ old ∈ s.pending, old.id ≠ q.id

/- RFC 4254 sections 4 and 5.4. This is the temporal response obligation,
   not a claim that an uncooperative peer/application eventually replies. -/
def RequestProgress (states : Nat → State) (q : Pending) (start : Nat) : Prop :=
  ∃ n, start ≤ n ∧ RequestResolved (states n) q

/- RFC 4254 sections 4 and 5.4. Fairness is explicit: if a request stays
   unresolved, the decision consumer eventually answers its name or a timer
   services an unanswered expired decision. Older requests of the same owner
   must receive decisions or expire first; polling, draining transport output,
   and completing rekey are required. No ordering across owners is assumed. -/
def RequestFair (states : Nat → State) (events : Nat → Input) (q : Pending) : Prop :=
  ∀ start, (∀ n, start ≤ n → ¬RequestResolved (states n) q) →
    ∃ n, start ≤ n ∧ (events n = .answer q.id ∨
      (∃ now old, events n = .tick now ∧ old ∈ (states n).pending ∧
        old.owner = q.owner ∧ old.refusable = false ∧ old.answer = none ∧ old.deadline ≤ now))

/- RFC 4254 sections 4 and 5.4: ordered answers remove the answered name. -/
theorem answer_removes (s t : State) (id : Nat) (o a)
    (h : Step s (.answer id) t o a) : ∀ q ∈ t.pending, q.id ≠ id := by
  cases h <;> simp_all

/- RFC 4254 sections 4 and 5.4: fair answer/timeout servicing suffices for
   eventual response or termination. Pending-name ownership is explicitly
   fixed along the run; no successful application decision is assumed. -/
theorem request_progress (states events) (run : Run states events) (q : Pending)
    (fair : RequestFair states events q)
    (owners : ∀ n old, old ∈ (states n).pending → old.id = q.id → old.owner = q.owner)
    (start : Nat) : RequestProgress states q start := by
  classical
  by_contra hdone
  have unresolved : ∀ n, start ≤ n → ¬RequestResolved (states n) q := by
    intro n hn hp
    exact hdone ⟨n, hn, hp⟩
  obtain ⟨n, hn, event⟩ := fair start unresolved
  rcases run n with ⟨o, a, step⟩ | ⟨closed, _⟩
  · rcases event with answer | ⟨now, old, tick, mem, owner, kept, unanswered, expired⟩
    · rw [answer] at step
      have removed := answer_removes _ _ _ _ _ step
      exact unresolved (n + 1) (by omega) (Or.inr (Or.inr removed))
    · have expires : ownerExpired (states n).pending now q.owner = true := by
        simp only [ownerExpired, List.any_eq_true]
        exact ⟨old, mem, by simp [owner, kept, unanswered, expired, Pending.lapsed]⟩
      have removed : ∀ old ∈ (tickState (states n) now).pending, old.id ≠ q.id := by
        intro other hm hid
        by_cases auth : ownerExpired (states n).pending now .password = true
        · simp [tickState, auth, terminated] at hm
        · simp only [tickState, auth, Bool.false_eq_true, ↓reduceIte,
            List.mem_map, List.mem_filter] at hm
          obtain ⟨kept, ⟨hk, hf⟩, rfl⟩ := hm
          have hkid : kept.id = q.id := by
            unfold refuseLapsed at hid
            split at hid <;> simpa using hid
          have sameOwner : kept.owner = q.owner := owners n kept hk hkid
          simp [sameOwner, expires] at hf
      rw [tick] at step
      have next : states (n + 1) = tickState (states n) now := by
        generalize hbefore : states n = s at step ⊢
        generalize hafter : states (n + 1) = t at step ⊢
        cases step
        rfl
      exact unresolved (n + 1) (by omega) (Or.inr (Or.inr (by simpa [next] using removed)))
  · exact unresolved n hn (Or.inl closed)

/- RFC 4254 section 5.2: a nonempty reserved queue has an enabled positive
   emission once confirmation is sent, unless reset or peer CLOSE intervenes. -/
theorem queued_emission_enabled (c : Channel) (hv : c.Valid) (hq : 0 < c.queued)
    (hc : c.confirmed = true) (hr : c.receivedClose = false) (ha : c.reset = false)
    (he : c.sentEof = false) (hclose : c.sentClose = false) :
    ∃ d o a, ChannelStep c (.emit 1) d o a := by
  refine ⟨_, _, _, ChannelStep.emit c 1 hc hr he hclose ha (by omega) (by omega) ?_ (by omega)⟩
  exact hv.2.2.2.2.1

/- RFC 4254 section 5.3: local closure needs peer cooperation. Persistent
   waiting for peer CLOSE is eventually serviced by an actual close input.
   No amount of local output fairness can force a silent peer to respond. -/
def CloseFair (states : Nat → Channel) (events : Nat → ChannelMessage) : Prop :=
  ∀ start, (states start).sentClose = true →
    (∀ n, start ≤ n → ¬(states n).Terminal) →
    ∃ n, start ≤ n ∧ events n = .close

/- RFC 4254 section 5.3: with peer close fairness, the close handshake
   eventually completes, independent of the channel data window. -/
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
   read. With persistent undelivered data, read credit and polling must
   eventually service a positive data delivery. The positive count describes
   the scheduled read step; peer close can terminate the obligation. -/
def ReadFair (states : Nat → Channel) (events : Nat → ChannelMessage) (target : Nat) : Prop :=
  ∀ start, (∀ n, start ≤ n →
    ¬(target ≤ (states n).delivered ∨ (states n).reset = true ∨ (states n).receivedClose = true)) →
    ∃ n count, start ≤ n ∧ events n = .delivered count ∧ 0 < count

/- RFC 4254 sections 5.2 and 6.6: this is the receive-side progress
   obligation; no per-byte acknowledgement is invented at the SSH layer. -/
def DeliveryProgress (states : Nat → Channel) (target start : Nat) : Prop :=
  ∃ n, start ≤ n ∧ (target ≤ (states n).delivered ∨ (states n).reset = true ∨ (states n).receivedClose = true)

/- RFC 4254 sections 5.2 and 6.6: under read fairness every buffered prefix
   is eventually delivered or the channel is aborted. -/
theorem received_prefix_progress (states events) (run : ChannelRun states events)
    (target : Nat) (fair : ReadFair states events target) (start : Nat) :
    DeliveryProgress states target start := by
  classical
  suffices ∀ k start, target - (states start).delivered = k →
      DeliveryProgress states target start from this _ start rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro start hk
    by_contra hdone
    have unresolved : ∀ n, start ≤ n →
        ¬(target ≤ (states n).delivered ∨ (states n).reset = true ∨ (states n).receivedClose = true) := by
      intro n hn hp
      exact hdone ⟨n, hn, hp⟩
    obtain ⟨n, count, hn, he, hb⟩ := fair start unresolved
    have hm : (states start).delivered ≤ (states n).delivered := by
      apply monotone_nat_of_le_succ (fun j => ?_) hn
      rcases run j with ⟨o, a, hs⟩ | ⟨_, hs⟩
      · exact delivered_monotone _ _ _ _ _ hs
      · rw [hs]
    have htarget : (states n).delivered < target := by
      have := unresolved n hn
      simp only [not_or, not_le] at this
      exact this.1
    have hnext : (states n).delivered + count = (states (n + 1)).delivered := by
      rcases run n with ⟨o, a, hs⟩ | ⟨ht, _⟩
      · rw [he] at hs
        have delivered : ∀ c d o a, ChannelStep c (.delivered count) d o a →
            c.delivered + count = d.delivered := by
          intro c d o a h
          cases h
          rfl
        exact delivered _ _ _ _ hs
      · exact False.elim ((unresolved n hn) (Or.inr (Or.inr ht.2)))
    obtain ⟨finish, hf, hp⟩ := ih (target - (states (n + 1)).delivered) (by omega) (n + 1) rfl
    exact hdone ⟨finish, by omega, hp⟩

/- RFC 4253 sections 7.2 and 9: no transport transition overwrites an
   existing session identifier, including successful rekey. -/
theorem transport_session_preserved (t u : Transport) (m o)
    (h : TransportStep t m u o) (session : List UInt8) (hs : t.session = some session) :
    u.session = some session := by
  cases h <;> simp_all [sessionAfter]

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

/- RFC 4254 section 5.4: a channel request without want-reply produces
   no response packet; global requests are likewise rejected only on demand. -/
theorem global_no_reply (s t : State) (request : Global) (bytes : Nat) (o a)
    (h : Step s (.globalRequest request false bytes) t o a) : o = [] := by
  cases h <;> rfl

/- RFC 4253 section 10: a supported service is accepted and rejection
   terminates the transport. A wrongly guessed packet is separately ignored. -/
theorem service_response (t u : Transport) (name : String) (o)
    (h : TransportStep t (.service name) u o) (hd : t.discardGuess = false) :
    (u.phase = .authentication ∧ o = [.serviceAccept name]) ∨
    (u.phase = .closed ∧ o = [.disconnect .service]) := by
  cases h <;> simp_all

/- RFC 4253 section 7.3: the actual send transition both stamps NEWKEYS
   with old keys and switches the following outgoing packets to the new epoch. -/
theorem send_keys_switch (s t : State) (o a) (h : Step s .sendKeys t o a) :
    o = [emit s.transport .newKeys] ∧ t.transport.outgoing = s.transport.epoch := by
  cases h
  simp [account]

/- RFC 4254 section 5.1: an admitted channel needs output scheduling
   fairness before its confirmation is sent. Peer close or abort can intervene. -/
def OpenFair (states : Nat → Channel) (events : Nat → ChannelMessage) : Prop :=
  ∀ start, (∀ n, start ≤ n → ¬((states n).confirmed = true ∨
    (states n).sentClose = true ∨ (states n).receivedClose = true)) →
    ∃ n, start ≤ n ∧ events n = .confirm

/- RFC 4254 section 5.1: fair output eventually confirms an admitted
   session channel, or closure aborts its establishment. -/
theorem open_progress (states events) (run : ChannelRun states events)
    (fair : OpenFair states events) (start : Nat) :
    ∃ n, start ≤ n ∧ ((states n).confirmed = true ∨
      (states n).sentClose = true ∨ (states n).receivedClose = true) := by
  classical
  by_contra hdone
  have unresolved : ∀ n, start ≤ n → ¬((states n).confirmed = true ∨
      (states n).sentClose = true ∨ (states n).receivedClose = true) := by
    intro n hn ht
    exact hdone ⟨n, hn, ht⟩
  obtain ⟨n, hn, he⟩ := fair start unresolved
  rcases run n with ⟨o, a, step⟩ | ⟨terminal, _⟩
  · rw [he] at step
    have confirmed : ∀ c d o a, ChannelStep c .confirm d o a → d.confirmed = true := by
      intro c d o a h
      cases h
      rfl
    exact unresolved (n + 1) (by omega) (Or.inl (confirmed _ _ _ _ step))
  · exact unresolved n hn (Or.inr (Or.inl terminal.1))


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

/- RFC 4254 section 4: a refusal owed after every pending request leaves
   only once no reply-wanted global request is pending. -/
theorem trailing_refusal_waits (s t : State) (o a) (h : Step s .refuse t o a)
    (hr : t.refusals < s.refusals) : ∀ q ∈ s.pending, q.repliedGlobal = false := by
  cases h <;> simp_all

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

/- RFC 4254 sections 4, 5.1 and 7: an unanswered open or global request
   past its deadline is refused in its turn, not dropped. -/
theorem lapsed_refused (now : Nat) (q : Pending) (hr : q.refusable = true)
    (hl : q.lapsed now = true) :
    (refuseLapsed now q).answer = some false ∧ (refuseLapsed now q).reported = true := by
  simp [refuseLapsed, hr, hl]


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


/- RFC 4254 section 6.10: a reported exit leaves before the channel's EOF. -/
theorem exit_precedes_eof (c d : Channel) (o a) (h : ChannelStep c .sendEof d o a) :
    c.exit = none := by
  cases h
  assumption

/- RFC 4254 section 6.10: a reported exit leaves before the channel's CLOSE. -/
theorem exit_precedes_close (c d : Channel) (o a) (h : ChannelStep c .sendClose d o a) :
    c.exit = none := by
  cases h
  assumption

/- RFC 4254 section 6.10: the notice follows the queued data and carries
   the reported exit to the peer's channel number. -/
theorem exit_after_data (c d : Channel) (o a) (h : ChannelStep c .sendExit d o a) :
    c.queued = 0 ∧ ∃ e, c.exit = some e ∧ o = [.exit c.peer e] ∧ d.exit = none := by
  cases h with
  | sendExit e he hq => exact ⟨hq, e, he, rfl, rfl⟩

/- RFC 4254 section 6.10: no data is taken once the program has ended. -/
theorem no_write_after_exit (c d : Channel) (n : Nat) (o a)
    (h : ChannelStep c (.send n) d o a) : c.exited = false := by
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


/- RFC 4254 section 6.8: xon-xoff is reported to the application as a
   notice, with no reply. -/
theorem xonXoff_is_notice (clientCanDo : Bool) : (Request.xonXoff clientCanDo).notice = true := rfl

/- RFC 4254 sections 6.5, 6.3.1, 6.8 and 6.10: removing an answered notice
   neither starts a program nor changes an X11 grant. -/
theorem notice_changes_no_channel (r : Request) (hn : r.notice = true) :
    r.starts = false ∧ ∀ accepted g, grantAfter r accepted g = g := by
  cases r <;> simp_all [Request.notice, Request.starts, grantAfter]


/- RFC 4254 sections 6.7 and 6.9: window-change and signal carry no reply
   flag and take no decision; they are reported as notices. -/
theorem windowChange_signal_are_notices (columns rows width height : Nat) (name : String) :
    (Request.windowChange columns rows width height).notice = true ∧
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
    cases hr
    rfl

end SshSpec
