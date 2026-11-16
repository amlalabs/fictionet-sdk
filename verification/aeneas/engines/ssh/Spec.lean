module
public import Mathlib.Tactic
@[expose] public section

namespace SshSpec

/- This is the server's decoded-message specification, independent of the
   implementation. RFC 4253 sections 4, 6, 7, 9, 10, 11 and RFC 4254
   sections 4, 5, 6 define the obligations below. Cryptographic primitives,
   byte decoding, and application policy are parameters, not proved facts.
   RFC 4252 sections 5 and 8 supply the password service boundary only. -/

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
  | globalFailure
  | data (peer bytes : Nat)
  | windowAdjust (peer bytes : Nat)
  | eof (peer : Nat)
  | close (peer : Nat)
  | requestReply (peer : Nat) (accepted : Bool)
  deriving DecidableEq

/- RFC 4254 sections 5.4, 6.2, 6.4, 6.5, 6.7 and 6.9. Request
   payloads are delivered unchanged to application policy; that policy owns
   terminal allocation, environment filtering and execution authorization.
   Exit notifications are server-to-client messages, not accepted requests. -/
inductive Request where
  | pty (terminal : String) (columns rows pixelWidth pixelHeight : Nat) (modes : List UInt8)
  | env (name value : List UInt8)
  | shell
  | exec (command : List UInt8)
  | subsystem (name : String)
  | windowChange (columns rows pixelWidth pixelHeight : Nat)
  | signal (name : String)
  | unsupported
  deriving DecidableEq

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

/- RFC 4254 sections 5.1 and 5.3: a number remains allocated until BOTH
   CLOSE messages have been exchanged. EOF is independent in each direction. -/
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
      (hw : bytes ≤ c.credit) (hs : bytes ≤ c.send) (hb : c.queued + bytes ≤ 4096) :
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
      (hn : 0 < more) (hw : c.credit + more ≤ c.send)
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
      (hq : c.queued = 0) (hconfirm : c.confirmed = true) :
      ChannelStep c .sendEof { c with
        sentEof := true,
        credit := 0 } [.eof c.peer] []
  | sendClose (c) (hc : c.sentClose = false) (hq : c.queued = 0)
      (hconfirm : c.confirmed = true) :
      ChannelStep c .sendClose { c with
        sentClose := true,
        credit := 0 } [.close c.peer] []
  | close (c) (hc : c.receivedClose = false) :
      ChannelStep c .close { c with
        receivedClose := true,
        sentClose := true,
        credit := 0,
        queued := 0,
        adjust := 0 }
        (if c.sentClose then [] else [.close c.peer]) []
  | reset (c) (hc : ¬c.Terminal) (hr : c.reset = false) :
      ChannelStep c .reset { c with
        sentClose := true,
        reset := true,
        credit := 0,
        queued := 0,
        buffered := [],
        adjust := 0 }
        (if c.sentClose then [] else [.close c.peer]) [.closed c.localId]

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

/- RFC 4254 sections 4 and 5.4; RFC 4252 section 5. Pending names and
   deadlines are engine policy. Reply order is per owner, not global across
   channels; none is the authentication owner. -/
structure Pending where
  id : Nat
  owner : Option Nat
  request : Request
  wantReply : Bool
  reported : Bool := false
  answer : Option Bool := none
  deadline : Nat
  bytes : Nat := 0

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

/- RFC 4254 sections 5.1 and 5.2. These resource choices describe this
   engine subset, not universal SSH restrictions. -/
structure State where
  transport : Transport
  channels : List Channel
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
  s.channels.length ≤ s.capacity ∧ s.pending.length ≤ s.capacity ∧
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
    pending := [] }

/- RFC 4254 section 5.4: decision expiry is engine policy, implemented by
   closing the owner, not by sending a nonstandard timeout response. -/
def ownerExpired (pending : List Pending) (now : Nat) (owner : Option Nat) : Bool :=
  pending.any (fun q => q.owner == owner && q.answer.isNone && decide (q.deadline ≤ now))

/- RFC 4254 section 5.3: CLOSE is required unless already sent; a transport
   timeout emits no more channel messages. -/
def timeoutOutputs (s : State) (now : Nat) : List Output :=
  if ownerExpired s.pending now none then [] else
  s.channels.filterMap (fun c =>
    if ownerExpired s.pending now (some c.localId) && !c.sentClose
    then some (.close c.peer) else none)

/- RFC 4253 section 11.1; RFC 4254 section 5.3: a timer services all
   expired owners in one tick; an authentication timeout ends the transport. -/
def tickState (s : State) (now : Nat) : State :=
  if ownerExpired s.pending now none then terminated { s with now } else
  { s with
    now,
    transport := account s.transport s.transport false (timeoutOutputs s now),
    pending := s.pending.filter (fun q => !ownerExpired s.pending now q.owner),
    channels := s.channels.map (fun c => if ownerExpired s.pending now (some c.localId) then { c with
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
  | decision (password : Bool) (id : Nat) (accepted : Bool)
  | answer (id : Nat)
  | tick (now : Nat)
  | «open» (session : Bool) (peer window packet : Nat)
  | channel (localId : Nat) (message : ChannelMessage)
  | request (localId : Nat) (request : Request) (wantReply : Bool) (bytes : Nat)
  | globalRequest (wantReply : Bool)
  | retire (localId : Nat)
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
    receivePacket := s.receivePacket }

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
          owner := none,
          request := .unsupported,
          wantReply := true,
          reported := !supported,
          answer := if supported then none else some false,
          deadline := s.now + s.timeout,
          bytes }] } [] []
  | reported (s q) (hp : s.transport.phase ≠ .closed) (hq : q ∈ s.pending)
      (hr : q.reported = false) :
      Step s (.reported q.id) { s with pending := s.pending.map (fun old => if old.id = q.id then { old with reported := true } else old) } []
        [match q.owner with | none => .password q.id | some id => .request q.id id q.request]
  | decision (s q password accepted) (hp : s.transport.phase ≠ .closed) (hq : q ∈ s.pending)
      (hr : q.reported = true) (ha : q.answer = none) (ht : s.now < q.deadline)
      (ho : q.owner.isNone = password) :
      Step s (.decision password q.id accepted) { s with
        pending := s.pending.map (fun old => if old.id = q.id then { old with answer := some accepted } else old) } [] []
  | staleDecision (s password id accepted) (hp : s.transport.phase ≠ .closed)
      (h : ∀ q ∈ s.pending, q.id = id →
        q.owner.isNone ≠ password ∨ q.reported = false ∨ q.answer ≠ none ∨ q.deadline ≤ s.now) :
      Step s (.decision password id accepted) s [] []
  | passwordAnswer (s q accepted) (hp : s.transport.phase = .authentication)
      (hq : FirstPending q s.pending) (ho : q.owner = none) (ha : q.answer = some accepted) :
      Step s (.answer q.id) { s with
        transport := account s.transport { s.transport with phase := if accepted then .connection else .authentication } false [.authentication accepted],
        pending := s.pending.filter (fun old => old.id ≠ q.id) }
        [emit s.transport (.authentication accepted)] []
  | «open» (s peer window packet) (hp : s.transport.phase = .connection)
      (hc : s.channels.length < s.capacity) (hn : s.nextChannel < modulus)
      (hw : window < modulus) (hpeer : peer < modulus) (hpacket : 0 < packet ∧ packet < modulus)
      (hu : ∀ c ∈ s.channels, c.peer ≠ peer)
      (hl : (openedChannel s peer window packet).Valid) :
      Step s (.«open» true peer window packet) { s with
        transport := account s.transport s.transport true [],
        channels := s.channels ++ [openedChannel s peer window packet],
        nextChannel := s.nextChannel + 1 }
        [] []
  | rejectOpen (s session peer window packet)
      (hp : s.transport.phase = .connection)
      (hr : session = false ∨ s.capacity ≤ s.channels.length ∨ modulus ≤ s.nextChannel ∨ packet = 0) :
      Step s (.«open» session peer window packet) { s with transport := account s.transport s.transport true [.openFailure peer (if session then 4 else 3)] }
        [emit s.transport (.openFailure peer (if session then 4 else 3))] []
  | channel (s c d m outputs deliveries received)
      (hp : s.transport.phase = .connection) (hc : c ∈ s.channels)
      (h : ChannelStep c m d outputs deliveries)
      (hr : received = (match m with | .adjust _ | .data _ _ | .eof | .close => true | _ => false)) :
      Step s (.channel c.localId m) { s with
        transport := account s.transport s.transport received outputs,
        channels := replaceChannel s.channels d,
        pending := if d.sentClose then s.pending.filter (fun q => q.owner ≠ some c.localId) else s.pending }
        (emissions s.transport outputs) deliveries
  | badWrite (s c bytes d outputs deliveries)
      (hp : s.transport.phase = .connection) (hc : c ∈ s.channels)
      (hclose : c.sentClose = false) (hbad : c.credit < bytes ∨ c.sentEof = true)
      (hr : ChannelStep c .reset d outputs deliveries) :
      Step s (.channel c.localId (.send bytes)) { s with
        transport := account s.transport s.transport false outputs,
        channels := replaceChannel s.channels d,
        pending := s.pending.filter (fun q => q.owner ≠ some c.localId) }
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
        pending := s.pending.filter (fun q => q.owner ≠ some c.localId) }
        (emissions s.transport outputs) deliveries
  | request (s c request reply bytes) (hp : s.transport.phase = .connection)
      (hc : c ∈ s.channels) (hclose : c.sentClose = false)
      (hcap : s.pending.length < s.capacity) (ht : 0 < s.timeout)
      (hb : bytes ≤ 32768 ∧ pendingBytes s.pending + bytes ≤ 35016)
      (hn : s.nextPending + 1 < 2 ^ 64) (hd : s.now + s.timeout < 2 ^ 64) :
      Step s (.request c.localId request reply bytes) { s with
        transport := account s.transport s.transport true [],
        nextPending := s.nextPending + 1,
        pending := s.pending ++ [{
          id := s.nextPending,
          owner := some c.localId,
          request,
          wantReply := reply,
          reported := request = .unsupported || (request.starts && c.started),
          answer := if request = .unsupported ∨ (request.starts = true ∧ c.started = true) then some false else none,
          deadline := s.now + s.timeout,
          bytes }] } [] []
  | requestAnswer (s c q proposed)
      (hp : s.transport.phase = .connection) (hc : c ∈ s.channels) (hclose : c.sentClose = false)
      (hq : FirstPending q s.pending) (ho : q.owner = some c.localId)
      (ha : q.answer = some proposed) :
      Step s (.answer q.id) { s with
        transport := account s.transport s.transport false (if q.wantReply then [.requestReply c.peer (acceptRequest q.request c.started proposed)] else []),
        channels := replaceChannel s.channels { c with started := c.started || (acceptRequest q.request c.started proposed && q.request.starts) },
        pending := s.pending.filter (fun old => old.id ≠ q.id) }
        (if q.wantReply then [emit s.transport (.requestReply c.peer (acceptRequest q.request c.started proposed))] else []) []
  | globalRequest (s reply) (hp : s.transport.phase = .connection) :
      Step s (.globalRequest reply) { s with transport := account s.transport s.transport true (if reply then [.globalFailure] else []) }
        (if reply then [emit s.transport .globalFailure] else []) []
  | tick (s now) (hp : s.transport.phase = .authentication ∨ s.transport.phase = .connection)
      (ht : s.now ≤ now) (hb : now < 2 ^ 64) :
      Step s (.tick now) (tickState s now)
        (emissions s.transport (timeoutOutputs s now))
        (if ownerExpired s.pending now none then [.error .timeout] else
          s.channels.filterMap (fun c =>
            if ownerExpired s.pending now (some c.localId) && !c.reset
            then some (.closed c.localId) else none))
  | retire (s c) (hp : s.transport.phase = .connection) (hc : c ∈ s.channels)
      (ht : c.Terminal) (hb : c.buffered = []) :
      Step s (.retire c.localId) { s with
        channels := s.channels.filter (fun old => old.localId ≠ c.localId),
        pending := s.pending.filter (fun q => q.owner ≠ some c.localId) }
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
  (∃ id, q.owner = some id ∧ ∀ c ∈ s.channels, c.localId = id → c.sentClose = true) ∨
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
        old.owner = q.owner ∧ old.answer = none ∧ old.deadline ≤ now))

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
  · rcases event with answer | ⟨now, old, tick, mem, owner, unanswered, expired⟩
    · rw [answer] at step
      have removed := answer_removes _ _ _ _ _ step
      exact unresolved (n + 1) (by omega) (Or.inr (Or.inr removed))
    · have expires : ownerExpired (states n).pending now q.owner = true := by
        simp only [ownerExpired, List.any_eq_true]
        exact ⟨old, mem, by simp [owner, unanswered, expired]⟩
      have removed : ∀ old ∈ (tickState (states n) now).pending, old.id ≠ q.id := by
        intro other hm hid
        by_cases auth : ownerExpired (states n).pending now none = true
        · simp [tickState, auth, terminated] at hm
        · simp only [tickState, auth, Bool.false_eq_true, ↓reduceIte,
            List.mem_filter] at hm
          have sameOwner : other.owner = q.owner := owners n other hm.1 hid
          simpa [sameOwner, expires] using hm.2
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
theorem global_no_reply (s t : State) (o a)
    (h : Step s (.globalRequest false) t o a) : o = [] := by
  cases h
  rfl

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

end SshSpec
