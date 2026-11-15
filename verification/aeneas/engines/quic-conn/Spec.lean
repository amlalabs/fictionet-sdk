namespace QuicSpec

/-- RFC 9001 section 4.1 distinguishes handshake completion and confirmation;
RFC 9000 section 10.2 distinguishes closing, draining and discarded state. -/
inductive State where
  | handshaking | active | confirmed | closing | draining | closed
  deriving DecidableEq

inductive Role where
  | client | server
  deriving DecidableEq

inductive Message where
  | tlsComplete | handshakeDone | localClose | peerClose | timeout
  deriving DecidableEq

/-- Completion is supplied only by TLS after checking Finished and installing
application keys. Confirmation at a client is an authenticated HANDSHAKE_DONE.
Timeout here means expiration of the closing or draining period. -/
inductive Step : Role → State → Message → State → Prop where
  | completeClient : Step .client .handshaking .tlsComplete .active
  | completeServer : Step .server .handshaking .tlsComplete .confirmed
  | confirm : Step role .active .handshakeDone .confirmed
  | close (live : s ∈ [State.handshaking, .active, .confirmed]) :
      Step role s .localClose .closing
  | peerClose (live : s ∈ [State.handshaking, .active, .confirmed, .closing]) :
      Step role s .peerClose .draining
  | expireClosing : Step role .closing .timeout .closed
  | expireDraining : Step role .draining .timeout .closed
  | closing (other : m ≠ .peerClose ∧ m ≠ .timeout) : Step role .closing m .closing
  | draining (other : m ≠ .timeout) : Step role .draining m .draining
  | closed : Step role .closed m .closed
  | unchanged (live : s ∈ [State.handshaking, .active, .confirmed])
      (irrelevant : match s with
        | .handshaking => m = .handshakeDone ∨ m = .timeout
        | .active => m = .tlsComplete ∨ m = .timeout
        | .confirmed => m = .tlsComplete ∨ m = .handshakeDone ∨ m = .timeout
        | _ => False) : Step role s m s

inductive Space where
  | initial | handshake | application
  deriving DecidableEq

/-- RFC 9000 sections 12.3 and 12.5. Packet numbers never reset on key changes.
The application space is shared by early data and application data. -/
structure Numbers where
  initial : Nat
  handshake : Nat
  application : Nat

def Numbers.get (n : Numbers) : Space → Nat
  | .initial => n.initial
  | .handshake => n.handshake
  | .application => n.application

inductive Reserve : Nat → Nat → Nat → Prop where
  | next (room : n < 2^62) : Reserve n n (n+1)

/-- RFC 9000 section 19.6 and RFC 9001 section 4.1.3. A CRYPTO stream has
independent offsets per encryption level, and no final-size marker. Already
received bytes keep their first value, including across retransmission. -/
structure Crypto where
  capacity : Nat
  bytes : Nat → Option UInt8
  delivered : Nat

def Insert (s : Crypto) (offset : Nat) (data : List UInt8) (t : Crypto) : Prop :=
  offset + data.length ≤ s.capacity ∧
  t.capacity = s.capacity ∧ t.delivered = s.delivered ∧
  ∀ i, t.bytes i = match s.bytes i with
    | some b => some b
    | none => if offset ≤ i then data[i-offset]? else none

def Deliver (s : Crypto) (data : List UInt8) (t : Crypto) : Prop :=
  t.bytes = s.bytes ∧ t.capacity = s.capacity ∧
  t.delivered = s.delivered + data.length ∧
  t.delivered ≤ s.capacity ∧
  ∀ i b, data[i]? = some b → s.bytes (s.delivered+i) = some b

def CanSend (s : State) : Prop := s ∈ [.handshaking, .active, .confirmed, .closing]
def CanDeliver (s : State) : Prop := s ∈ [.handshaking, .active, .confirmed]

/-- These are obligations for the complete Rust packet and buffer machinery;
their definitions do not assume the obligations hold. -/
def NoNumberReuse (trace : List (Space × Nat)) : Prop := trace.Pairwise (· ≠ ·)

def CryptoDelivery (original : List UInt8) (chunks : List (Nat × List UInt8)) : Prop :=
  (chunks.map Prod.snd).flatten = original ∧
  ∀ before item after, chunks = before ++ item :: after →
    item.1 = ((before.map Prod.snd).flatten).length

inductive Frame where
  | padding | ping | ack | crypto | transportClose | applicationClose | handshakeDone
  deriving DecidableEq

/-- The connection frames in RFC 9000 Table 3. Stream and path-management
frames belong to the other QUIC machines. Early data cannot carry CRYPTO. -/
def FrameAllowed (role : Role) (space : Space) (frame : Frame) : Prop :=
  match frame with
  | .padding | .ping | .ack | .crypto | .transportClose => True
  | .applicationClose => space = .application
  | .handshakeDone => space = .application ∧ role = .client

structure Machine where
  role : Role
  phase : State
  next : Space → Nat
  crypto : Space → Crypto
  readKeys : Space → Bool
  writeKeys : Space → Bool
  readCredit : Space → Nat
  received : Space → List Nat
  validated : Bool
  receivedBytes : Nat
  sentBytes : Nat
  closeDeadline : Option Nat
  parametersChecked : Bool

inductive Action where
  | install (space : Space)
  | transmit (space : Space) (number bytes : Nat)
  | receiveCrypto (space : Space) (offset : Nat) (data : List UInt8)
  | deliverCrypto (space : Space) (data : List UInt8)
  | read (space : Space) (more : Nat)
  | phase (message : Message)

def setAt (f : Space → α) (space : Space) (value : α) : Space → α :=
  fun key => if key = space then value else f key

/-- RFC transport effects independent of packet parsing and cryptographic
primitives. Receive actions presuppose successful packet authentication;
transmit labels denote packets actually released to UDP. -/
inductive MachineStep : Machine → Action → Machine → Prop where
  | install (live : CanDeliver s.phase) (fresh : s.writeKeys space = false) :
      MachineStep s (.install space)
        { s with readKeys := setAt s.readKeys space true,
                 writeKeys := setAt s.writeKeys space true }
  | transmit (live : CanSend s.phase) (keys : s.writeKeys space = true)
      (reserve : Reserve (s.next space) number next)
      (amplification : s.role = .server → s.validated = false →
        s.sentBytes + bytes ≤ 3 * s.receivedBytes) :
      MachineStep s (.transmit space number bytes)
        { s with next := setAt s.next space next, sentBytes := s.sentBytes + bytes }
  | receiveCrypto (live : CanDeliver s.phase) (keys : s.readKeys space = true)
      (insert : Insert (s.crypto space) offset data crypto) :
      MachineStep s (.receiveCrypto space offset data)
        { s with crypto := setAt s.crypto space crypto }
  | deliverCrypto (live : CanDeliver s.phase)
      (credit : data.length ≤ s.readCredit space)
      (delivery : Deliver (s.crypto space) data crypto) :
      MachineStep s (.deliverCrypto space data)
        { s with crypto := setAt s.crypto space crypto,
                 readCredit := setAt s.readCredit space (s.readCredit space - data.length) }
  | read (live : CanDeliver s.phase) :
      MachineStep s (.read space more)
        { s with readCredit := setAt s.readCredit space (s.readCredit space + more) }
  | phase (allowed : Step s.role s.phase message phase)
      (parameters : message = .tlsComplete → s.parametersChecked = true) :
      MachineStep s (.phase message) { s with phase }

/-- RFC 9000 sections 7.3, 7.4 and 18.2. Values here are the decoded
parameters, including the defaults for parameters the peer omitted. -/
structure Parameters where
  identifiers : List Nat
  sourceId : Option (List UInt8)
  originalId : Option (List UInt8)
  retryId : Option (List UInt8)
  resetToken : Option (List UInt8)
  preferredAddress : Bool
  maxUdpPayload : Nat
  ackDelayExponent : Nat
  maxAckDelay : Nat
  activeIdLimit : Nat
  bidiStreams : Nat
  uniStreams : Nat

def ValidParameters (receiver : Role) (original peer : List UInt8)
    (p : Parameters) : Prop :=
  p.identifiers.Nodup ∧ p.sourceId = some peer ∧
  (receiver = .client → p.originalId = some original) ∧
  (receiver = .server → p.originalId = none ∧ p.resetToken = none ∧
    p.preferredAddress = false) ∧
  p.retryId = none ∧ 1200 ≤ p.maxUdpPayload ∧ p.ackDelayExponent ≤ 20 ∧
  p.maxAckDelay < 2^14 ∧ 2 ≤ p.activeIdLimit ∧
  p.bidiStreams ≤ 2^60 ∧ p.uniStreams ≤ 2^60

/-- RFC 9001 sections 4.1.1 and 8.2 require peer Finished and authenticated,
valid parameters before the connection is established. -/
def Establishes (finishedChecked parametersChecked : Bool) : Prop :=
  finishedChecked = true ∧ parametersChecked = true

end QuicSpec
