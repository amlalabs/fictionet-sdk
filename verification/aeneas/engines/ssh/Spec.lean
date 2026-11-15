module
public import Mathlib.Tactic
@[expose] public section

namespace SshSpec

/- RFC 4253 sections 4, 7, 9 and 10; RFC 4252 section 5. -/
inductive Phase where
  | version | algorithms | exchange | newKeys | service | authentication | connection | closed
  deriving DecidableEq

inductive Message where
  | version | algorithms | exchange | newKeys | service | authentication
  | authenticated | connection | ignore | disconnect
  deriving DecidableEq

inductive PhaseStep : Phase → Message → Phase → Prop where
  | version : PhaseStep .version .version .algorithms
  | algorithms : PhaseStep .algorithms .algorithms .exchange
  | exchange : PhaseStep .exchange .exchange .newKeys
  | newKeys (resume) (h : resume = .service ∨ resume = .authentication ∨ resume = .connection) :
      PhaseStep .newKeys .newKeys resume
  | service : PhaseStep .service .service .authentication
  | authentication : PhaseStep .authentication .authentication .authentication
  | authenticated : PhaseStep .authentication .authenticated .connection
  | connection : PhaseStep .connection .connection .connection
  | rekey (phase) (h : phase = .service ∨ phase = .authentication ∨ phase = .connection) :
      PhaseStep phase .algorithms .exchange
  | ignore (phase) (hv : phase ≠ .version) (hc : phase ≠ .closed) : PhaseStep phase .ignore phase
  | disconnect (phase) (h : phase ≠ .closed) : PhaseStep phase .disconnect .closed

def limit : Nat := 2 ^ 32 - 1

/- RFC 4254 sections 5.1 through 5.4 and 6.5. The channel identifiers
   belong to different namespaces on the two peers. -/
structure Channel where
  localId : Nat
  peer : Nat
  send : Nat
  receive : Nat
  packet : Nat
  sentEof : Bool
  receivedEof : Bool
  sentClose : Bool
  started : Bool
  deriving DecidableEq

def Bounded (c : Channel) : Prop := c.send ≤ limit ∧ c.receive ≤ limit

inductive ChannelMessage where
  | adjust (bytes : Nat)
  | data (bytes : Nat)
  | extendedData (bytes kind : Nat)
  | send (bytes : Nat)
  | consumed (bytes : Nat)
  | eof | sendEof | sendClose | close
  | request (starts accepted : Bool)

inductive ChannelStep (maxPacket : Nat) : Channel → ChannelMessage → Option Channel → Prop where
  | adjust (c bytes) (h : c.send + bytes ≤ limit) :
      ChannelStep maxPacket c (.adjust bytes) (some { c with send := c.send + bytes })
  | data (c bytes) (he : c.receivedEof = false) (hc : c.sentClose = false)
      (hw : bytes ≤ c.receive) (hp : bytes ≤ maxPacket) :
      ChannelStep maxPacket c (.data bytes) (some { c with receive := c.receive - bytes })
  | extendedData (c bytes kind) (he : c.receivedEof = false) (hc : c.sentClose = false)
      (hw : bytes ≤ c.receive) (hp : bytes ≤ maxPacket) :
      ChannelStep maxPacket c (.extendedData bytes kind) (some { c with receive := c.receive - bytes })
  | send (c bytes) (he : c.sentEof = false) (hc : c.sentClose = false)
      (hw : bytes ≤ c.send) (hp : bytes ≤ c.packet) :
      ChannelStep maxPacket c (.send bytes) (some { c with send := c.send - bytes })
  | consumed (c bytes) (h : c.receive + bytes ≤ limit) :
      ChannelStep maxPacket c (.consumed bytes) (some { c with receive := c.receive + bytes })
  | eof (c) (h : c.receivedEof = false) :
      ChannelStep maxPacket c .eof (some { c with receivedEof := true })
  | sendEof (c) (he : c.sentEof = false) (hc : c.sentClose = false) :
      ChannelStep maxPacket c .sendEof (some { c with sentEof := true })
  | sendClose (c) (h : c.sentClose = false) :
      ChannelStep maxPacket c .sendClose (some { c with sentClose := true })
  | close (c) : ChannelStep maxPacket c .close none
  | request (c starts accepted) (hc : c.sentClose = false)
      (hs : starts = false ∨ c.started = false) :
      ChannelStep maxPacket c (.request starts accepted)
        (some { c with started := c.started || (starts && accepted) })

/- The transport transcript and protection state are part of the full
   specification, beyond the translated phase and arithmetic functions. -/
structure State where
  phase : Phase
  resume : Phase
  authenticated : Bool
  receivedNewKeys : Bool
  sentNewKeys : Bool
  channels : List Channel
  receiveWindow : Nat
  receivePacket : Nat
  capacity : Nat
  passwordPending : Bool

def Invariant (s : State) : Prop :=
  s.channels.length ≤ s.capacity ∧
  s.channels.Pairwise (fun a b => a.localId ≠ b.localId ∧ a.peer ≠ b.peer) ∧
  (∀ c ∈ s.channels, Bounded c) ∧
  (s.phase = .connection → s.authenticated = true ∧
    s.receivedNewKeys = true ∧ s.sentNewKeys = true)

inductive PhaseEffect : State → Message → State → Prop where
  | phase (s next message) (h : PhaseStep s.phase message next)
      (hn : message = .newKeys → next = s.resume)
      (ha : message = .authenticated → s.phase = .authentication)
      (hc : message = .connection → s.authenticated = true) :
      PhaseEffect s message { s with
        phase := next,
        authenticated := s.authenticated || (message == .authenticated),
        receivedNewKeys := s.receivedNewKeys || (message == .newKeys),
        sentNewKeys := s.sentNewKeys || (message == .exchange),
        resume := if message == .algorithms && s.phase != .algorithms then s.phase else s.resume }

/- A channel is created only after authentication and both NEWKEYS.
   Every peer identifier must be unused and every window must fit uint32. -/
inductive Open : State → Channel → State → Prop where
  | session (s c) (hp : s.phase = .connection) (ha : s.authenticated = true)
      (hr : s.receivedNewKeys = true) (hs : s.sentNewKeys = true)
      (hc : s.channels.length < s.capacity) (hw : Bounded c)
      (hn : ∀ old ∈ s.channels, old.localId ≠ c.localId ∧ old.peer ≠ c.peer)
      (hm : 0 < c.packet) (he : c.receive = s.receiveWindow)
      (hf : c.sentEof = false ∧ c.receivedEof = false ∧ c.sentClose = false ∧ c.started = false) :
      Open s c { s with channels := s.channels ++ [c] }

inductive Input where
  | transport (message : Message)
  | passwordRequest
  | passwordDecision (accepted : Bool)
  | authenticationFailure
  | open (channel : Channel)
  | channel (localId : Nat) (message : ChannelMessage)
  | globalRequest
  | release
  | error

/- Wire messages and application decisions are separate steps. Rejecting
   an authentication method does not establish an authenticated session.
   Closing a channel removes its identifier from the transport's table. -/
inductive Step : State → Input → State → Prop where
  | transport (s next message) (h : PhaseEffect s message next)
      (hm : message ≠ .connection ∧ message ≠ .authentication ∧ message ≠ .authenticated) :
      Step s (.transport message) next
  | passwordRequest (s) (hp : s.phase = .authentication)
      (hk : s.receivedNewKeys = true ∧ s.sentNewKeys = true)
      (hw : s.passwordPending = false) :
      Step s .passwordRequest { s with passwordPending := true }
  | passwordDecision (s accepted) (hp : s.phase = .authentication)
      (hw : s.passwordPending = true) :
      Step s (.passwordDecision accepted) { s with
        phase := if accepted then .connection else .authentication,
        authenticated := accepted, passwordPending := false }
  | authenticationFailure (s) (hp : s.phase = .authentication) :
      Step s .authenticationFailure { s with passwordPending := false }
  | open (s c next) (h : Open s c next) : Step s (.open c) next
  | channel (s c next message) (hp : s.phase = .connection) (ha : s.authenticated = true)
      (hm : c ∈ s.channels) (h : ChannelStep s.receivePacket c message next) :
      Step s (.channel c.localId message) { s with
        channels := s.channels.filterMap (fun old =>
          if old.localId = c.localId then next else some old) }
  | globalRequest (s) (hp : s.phase = .connection) : Step s .globalRequest s
  | release (s) : Step s .release s
  | error (s) : Step s .error { s with phase := .closed }

/- Full refinement obligations: the implementation relation must be the
   Aeneas translation of Server.step, including message guards and effects. -/
def FullRefinement {Implementation : Type} (represents : Implementation → State → Prop)
    (implementationStep : Implementation → Input → Implementation → Prop) : Prop :=
  ∀ before after message specBefore,
    represents before specBefore → implementationStep before message after →
    ∃ specAfter, Step specBefore message specAfter ∧ represents after specAfter

end SshSpec
