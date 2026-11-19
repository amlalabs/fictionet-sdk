import TlsInvariant
import TlsTraceSnoc
import TlsAlertCodes

/-! # Engine runs refine the protocol's connection rules (spec done check 2)

`Tls.RuntimeTraceOk` is the protocol specification's relation over what one
endpoint does: the handshake messages it sends and verifies, application data
sent and delivered, alerts, closure, failures, the secrets it still holds,
and the API events of RFC 8446 sections 4.2.7, 4.6.1 and 6.1. This file
proves every run of the engine satisfies it, from both roles.

The engine's `Step` is a relation, so which messages one record carried is
fixed by the derivation rather than by its effects. `StepL` is `Step` with
each derivation's observations as an extra index: the same constructors and
premises, plus the list of events that derivation performs. `Step.label`
gives every step a labeling and `StepL.step` forgets it, so the labeled
relation has exactly the engine's behaviors. The main theorem quantifies over
every labeling of every run.

Each observation becomes one `Tls.RuntimeStep` (application data received
becomes the protocol's receive event followed by its delivery). Every event of
one step records the secrets the state holds after that step.
-/

namespace TlsEngine

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-! ## Observations -/

/-- What one engine step does, in the protocol's terms. -/
inductive Obs where
  | handshake (e : Tls.HandshakeEvent)
  | sendData (bytes : Bytes)
  | receiveData
  | sendAlert (a : Tls.AlertMsg)
  | receiveAlert (a : Tls.AlertMsg)
  | fatal
  | closeWrite
  | peerGroups
  | serverName (reported : Option Bytes)
  | endOfData
  | cacheTicket (ticket : Tls.NewSessionTicket) (ageMs : Nat)

/-- RFC 6066 section 3: the host_name entry of a ClientHello's server_name
extension, if any. -/
def hostName (w : Codec) (ch : ClientHello) : Option Bytes :=
  match (findExt ch.exts 0).bind (w.extension .ch 0) with
  | some (.names ns) => (ns.find? fun n => n.nameType == 0).map Tls.ServerName.name
  | _ => none

/-- The event of a handshake message from `sender`. -/
def messageEvent (sender : Side) (m : Body) : Tls.HandshakeEvent :=
  ⟨decide (sender = .server), m⟩

/-- The API observations of one committed message, matching `messageEffects`:
completion reports the negotiated parameters and, at a client, the server's
group preferences (RFC 8446 sections 4.2.7 and 4.6.1); a stored ticket is
cached at age zero. -/
def messageObs (w : Codec) (cfg : Config) (c : State) (sender : Side) (m : Body) : List Obs :=
  match m with
  | .finished _ => if sender = .client ∧ c.phase ≠ .connected then
      [.serverName (hostName w (helloOf c))] ++ (if cfg.side = .client then [.peerGroups] else [])
    else []
  | .newSessionTicket t => if cfg.side = .client ∧ t.ticketLifetime != 0 ∧
        c.ticketNonces.length < cfg.ticketLimit then [.cacheTicket t 0] else []
  | _ => []

/-- One committed message and what it reports. -/
def committedObs (w : Codec) (cfg : Config) (c : State) (sender : Side) (m : Body) : List Obs :=
  .handshake (messageEvent sender m) :: messageObs w cfg c sender m

/-- The ticket an engine-held PSK came from, as far as the cache rule of
RFC 8446 section 4.6.1 reads it: identity, lifetime and age offset. -/
def ticketOf (p : Psk) : Tls.NewSessionTicket :=
  ⟨UInt32.ofNat p.lifetime, p.ageAdd, [], p.identity, []⟩

/-- After a clock tick, every ticket the endpoint still caches, at its age. -/
def tickObs (c : State) : List Obs :=
  c.tickets.map fun p => .cacheTicket (ticketOf p) (c.nowMs - p.issuedAt)

/-! ## The labeled relations -/

inductive AbortL (w : Codec) (k : Crypto) (cfg : Config) :
    State → UInt8 → State → List Effect → List Obs → Prop where
  | alert (c d : State) (a : UInt8) (wire : Bytes) :
      c.writeClosed = false → c.outgoing.any Effect.isWire = false →
      SendRecord w k cfg { c with outgoing := [] } 21
        (Tls.alertG.enc ⟨2, a⟩) d wire →
      AbortL w k cfg c a (erase c) [.wire wire, .log a, .failed a, .closeWrite]
        [.fatal, .sendAlert ⟨2, a⟩, .closeWrite]
  | held (c : State) (a : UInt8) :
      c.writeClosed = false → c.outgoing.any Effect.isWire = true →
      AbortL w k cfg c a (erase c) [.log a, .failed a, .closeWrite] [.fatal, .closeWrite]
  | closed (c : State) (a : UInt8) :
      c.writeClosed = true → AbortL w k cfg c a (erase c) [.log a, .failed a] [.fatal]
  | exhausted (c : State) (a : UInt8) :
      (recordTraffic cfg c 21).epoch ≠ .plaintext →
      ((recordTraffic cfg c 21).sequence ≥ 2 ^ 64 ∨
       ∀ info, k.suite (trafficSuite c (recordTraffic cfg c 21)) = some info →
         (recordTraffic cfg c 21).sequence ≥ info.recordLimit) →
      AbortL w k cfg c a (erase c) [.log a, .failed a, .closeWrite] [.fatal, .closeWrite]

inductive ConsumeL (w : Codec) (k : Crypto) (cfg : Config) :
    State → Bytes → State → List Effect → List Obs → Nat → Prop where
  | empty (c : State) : ConsumeL w k cfg c [] { c with incomingFragment := [] } [] [] 0
  | prefix (c : State) (bytes : Bytes) :
      bytes ≠ [] → Incomplete bytes →
      ConsumeL w k cfg c bytes
        { c with incomingFragment := bytes, incomingEpoch := (readTraffic cfg c).epoch } [] [] 0
  | message (c d e : State) (bytes frame rest : Bytes) (m : Body) (first tail : List Effect)
      (obs : List Obs) (work : Nat) :
      Frame bytes frame rest → w.decode frame = .message m [] →
      ReceiveHandshake w k cfg c m rest d first → ConsumeL w k cfg d rest e tail obs work →
      ConsumeL w k cfg c bytes e (first ++ tail) (committedObs w cfg c cfg.side.peer m ++ obs)
        (frame.length + work)
  | malformed (c d : State) (bytes frame rest : Bytes) (effects : List Effect) (obs : List Obs) :
      Frame bytes frame rest → w.decode frame = .malformed → AbortL w k cfg c 50 d effects obs →
      ConsumeL w k cfg c bytes d effects obs frame.length
  | unknown (c d : State) (bytes frame rest : Bytes) (effects : List Effect) (obs : List Obs) :
      Frame bytes frame rest → w.decode frame = .unexpected → AbortL w k cfg c 10 d effects obs →
      ConsumeL w k cfg c bytes d effects obs frame.length
  | rejected (c d : State) (bytes frame rest : Bytes) (m : Body) (a : UInt8)
      (effects : List Effect) (obs : List Obs) :
      Frame bytes frame rest → w.decode frame = .message m [] →
      fault (handshakeChecks w k cfg c cfg.side.peer m) = some a →
      AbortL w k cfg c a d effects obs → ConsumeL w k cfg c bytes d effects obs frame.length
  | boundary (c d : State) (bytes frame rest : Bytes) (m : Body) (effects : List Effect)
      (obs : List Obs) :
      Frame bytes frame rest → w.decode frame = .message m [] → boundaryMessage m = true →
      rest ≠ [] → AbortL w k cfg c 10 d effects obs → ConsumeL w k cfg c bytes d effects obs frame.length
  | optional (c d : State) (bytes frame rest : Bytes) (m : Body) (a : UInt8)
      (effects : List Effect) (obs : List Obs) :
      Frame bytes frame rest → w.decode frame = .message m [] → OptionalPeerFault w k cfg c m a →
      AbortL w k cfg c a d effects obs → ConsumeL w k cfg c bytes d effects obs frame.length

inductive DeliverL (w : Codec) (k : Crypto) (cfg : Config) :
    State → UInt8 → Bytes → State → List Effect → List Obs → Prop where
  | handshake (c d : State) (bytes : Bytes) (effects : List Effect) (obs : List Obs)
      (work : Nat) :
      c.readCanceled = false → Good (contentChecks w cfg c 22 bytes) →
      ConsumeL w k cfg c (c.incomingFragment ++ bytes) d effects obs work →
      DeliverL w k cfg c 22 bytes d effects obs
  | application (c : State) (bytes : Bytes) :
      Good (contentChecks w cfg c 23 bytes) → c.readCanceled = false →
      DeliverL w k cfg c 23 bytes
        { c with earlyReceived := if earlyAllowed cfg c false then c.earlyReceived + bytes.length else c.earlyReceived }
        [.application bytes (decide (earlyAllowed cfg c false))] [.receiveData]
  | canceledData (c : State) (kind : UInt8) (bytes : Bytes) :
      c.readCanceled = true → kind ≠ 21 → Good (shapeChecks c kind bytes) →
      DeliverL w k cfg c kind bytes c [] []
  | canceledRejected (c d : State) (kind : UInt8) (bytes : Bytes) (a : UInt8)
      (effects : List Effect) (obs : List Obs) :
      c.readCanceled = true → kind ≠ 21 → fault (shapeChecks c kind bytes) = some a →
      AbortL w k cfg c a d effects obs → DeliverL w k cfg c kind bytes d effects obs
  | closure (c : State) (bytes : Bytes) (a : AlertMsg) :
      Good (contentChecks w cfg c 21 bytes) → decodeAlert bytes = some a → a.description = 0 →
      DeliverL w k cfg c 21 bytes { c with readClosed := true, incomingFragment := [] }
        [.peerAlert 0, .cleanEnd] [.receiveAlert a, .endOfData]
  | canceled (c : State) (bytes : Bytes) (a : AlertMsg) :
      Good (contentChecks w cfg c 21 bytes) → decodeAlert bytes = some a → a.description = 90 →
      DeliverL w k cfg c 21 bytes { c with readCanceled := true } [.peerAlert 90] [.receiveAlert a]
  | fatal (c : State) (bytes : Bytes) (a : AlertMsg) :
      Good (contentChecks w cfg c 21 bytes) → decodeAlert bytes = some a →
      a.description ≠ 0 → a.description ≠ 90 →
      DeliverL w k cfg c 21 bytes (erase c)
        [.peerAlert a.description, .log a.description, .failed a.description, .closeWrite]
        [.receiveAlert a, .closeWrite]
  | rejected (c d : State) (kind : UInt8) (bytes : Bytes) (a : UInt8) (effects : List Effect)
      (obs : List Obs) :
      (c.readCanceled = false ∨ kind = 21) → fault (contentChecks w cfg c kind bytes) = some a →
      AbortL w k cfg c a d effects obs → DeliverL w k cfg c kind bytes d effects obs

inductive ReceiveRecordL (w : Codec) (k : Crypto) (cfg : Config) :
    State → TLSPlaintext → State → List Effect → List Obs → Prop where
  | ccs (c : State) (r : TLSPlaintext) :
      r.ctype = 20 → Good (recordChecks cfg c r) → ReceiveRecordL w k cfg c r c [] []
  | plain (c d : State) (r : TLSPlaintext) (effects : List Effect) (obs : List Obs) :
      r.ctype ≠ 20 → Good (recordChecks cfg c r) →
      (readTraffic cfg c).epoch = .plaintext → DeliverL w k cfg c r.ctype r.fragment d effects obs →
      ReceiveRecordL w k cfg c r d effects obs
  | encrypted (c d : State) (r : TLSPlaintext) (info : SuiteInfo)
      (clear content : Bytes) (kind : UInt8) (effects : List Effect) (obs : List Obs) :
      Good (recordChecks cfg c r) → r.ctype = 23 → k.suite c.suite = some info →
      (readTraffic cfg c).epoch ≠ .plaintext → (readTraffic cfg c).sequence < 2 ^ 64 →
      k.aeadOpen c.suite (keyBytes w k c (readTraffic cfg c) info)
        (nonce w k c (readTraffic cfg c) info)
        (w.header r.ctype r.legacyRecordVersion r.fragment.length) r.fragment = some clear →
      clear.length ≤ 16385 → splitInner clear = some (kind, content) →
      DeliverL w k cfg (bumpRead cfg { c with earlySkipEnded := true }) kind content d effects obs →
      ReceiveRecordL w k cfg c r d effects obs
  | badHeader (c d : State) (r : TLSPlaintext) (a : UInt8) (effects : List Effect) (obs : List Obs) :
      fault (recordChecks cfg c r) = some a →
      (¬ Skippable cfg c r ∨ r.fragment.length > 16640) →
      AbortL w k cfg c a d effects obs → ReceiveRecordL w k cfg c r d effects obs
  | badMac (c d : State) (r : TLSPlaintext) (info : SuiteInfo) (effects : List Effect)
      (obs : List Obs) :
      Good (recordChecks cfg c r) → r.ctype = 23 → k.suite c.suite = some info →
      (readTraffic cfg c).epoch ≠ .plaintext → ¬ Skippable cfg c r →
      k.aeadOpen c.suite (keyBytes w k c (readTraffic cfg c) info)
        (nonce w k c (readTraffic cfg c) info)
        (w.header r.ctype r.legacyRecordVersion r.fragment.length) r.fragment = none →
      AbortL w k cfg c 20 d effects obs → ReceiveRecordL w k cfg c r d effects obs
  | badInner (c d : State) (r : TLSPlaintext) (info : SuiteInfo) (clear : Bytes)
      (a : UInt8) (effects : List Effect) (obs : List Obs) :
      Good (recordChecks cfg c r) → r.ctype = 23 → k.suite c.suite = some info →
      k.aeadOpen c.suite (keyBytes w k c (readTraffic cfg c) info)
        (nonce w k c (readTraffic cfg c) info)
        (w.header r.ctype r.legacyRecordVersion r.fragment.length) r.fragment = some clear →
      (if clear.length > 16385 then a = 22 else splitInner clear = none ∧ a = 10) →
      AbortL w k cfg c a d effects obs → ReceiveRecordL w k cfg c r d effects obs
  | skip (c : State) (r : TLSPlaintext) :
      Skippable cfg c r → r.fragment.length ≤ 16640 →
      (c.serverHello = none ∨ ∀ info, k.suite c.suite = some info →
        k.aeadOpen c.suite (keyBytes w k c c.read info) (nonce w k c c.read info)
          (w.header r.ctype r.legacyRecordVersion r.fragment.length) r.fragment = none) →
      c.earlySkipped + r.fragment.length ≤ cfg.earlySkipLimit →
      ReceiveRecordL w k cfg c r { c with earlySkipped := c.earlySkipped + r.fragment.length } [] []
  | skipExceeded (c d : State) (r : TLSPlaintext) (effects : List Effect) (obs : List Obs) :
      Skippable cfg c r → r.fragment.length ≤ 16640 →
      (c.serverHello = none ∨ ∀ info, k.suite c.suite = some info →
        k.aeadOpen c.suite (keyBytes w k c c.read info) (nonce w k c c.read info)
          (w.header r.ctype r.legacyRecordVersion r.fragment.length) r.fragment = none) →
      cfg.earlySkipLimit < c.earlySkipped + r.fragment.length →
      AbortL w k cfg c 10 d effects obs → ReceiveRecordL w k cfg c r d effects obs
  | exhausted (c d : State) (r : TLSPlaintext) (effects : List Effect) (obs : List Obs) :
      (readTraffic cfg c).sequence ≥ 2 ^ 64 →
      AbortL w k cfg c 80 d effects obs → ReceiveRecordL w k cfg c r d effects obs

/-- `LocalFlight` with the observations of each message. -/
inductive LocalFlightL (w : Codec) (k : Crypto) (cfg : Config) :
    State → List Body → State → List Effect → List Obs → Prop where
  | last (c : State) (m : Body) (phase : Phase) :
      nextPhase w c cfg.side m = some phase → Good (handshakeChecks w k cfg c cfg.side m) →
      SenderChecks w k cfg c.nowMs c cfg.side m → w.encodable m →
      LocalFlightL w k cfg c [m] (commitMessage w k cfg c cfg.side m phase)
        (messageEffects w k cfg c cfg.side m) (committedObs w cfg c cfg.side m)
  | more (c d : State) (m : Body) (rest : List Body) (phase : Phase) (effects : List Effect)
      (obs : List Obs) :
      boundaryMessage m = false → nextPhase w c cfg.side m = some phase →
      Good (handshakeChecks w k cfg c cfg.side m) → SenderChecks w k cfg c.nowMs c cfg.side m →
      w.encodable m →
      LocalFlightL w k cfg (commitMessage w k cfg c cfg.side m phase) rest d effects obs →
      LocalFlightL w k cfg c (m :: rest) d (messageEffects w k cfg c cfg.side m ++ effects)
        (committedObs w cfg c cfg.side m ++ obs)


/-- `Step` with the observations of each derivation. -/
inductive StepL (w : Codec) (k : Crypto) (cfg : Config) :
    State → Input → State → List Effect → List Obs → Prop where
  | receive (c d : State) (wire : Bytes) (r : TLSPlaintext) (effects : List Effect) (obs : List Obs) :
      c.failed = false → c.readClosed = false → ReadsRecords cfg c → decodeRecord wire = .ok r →
      ReceiveRecordL w k cfg c r d effects obs → StepL w k cfg c (.record wire) d effects obs
  | malformedRecord (c d : State) (wire : Bytes) (alert : UInt8) (effects : List Effect)
      (obs : List Obs) :
      c.failed = false → c.readClosed = false → ReadsRecords cfg c →
      decodeRecord wire = .error alert →
      AbortL w k cfg c alert d effects obs → StepL w k cfg c (.record wire) d effects obs
  | ignored (c : State) (wire : Bytes) :
      (c.failed = true ∨ c.readClosed = true) → StepL w k cfg c (.record wire) c [] []
  | send (c sent : State) (m : Body) (phase : Phase) (effects : List Effect) :
      c.failed = false → c.writeClosed = false → c.writeCanceled = false →
      nextPhase w c cfg.side m = some phase →
      Good (handshakeChecks w k cfg c cfg.side m) →
      SenderChecks w k cfg c.nowMs c cfg.side m →
      w.encodable m →
      SendChunks w k cfg c (w.encode m) sent effects →
      effects.length ≤ ((w.encode m).length + 16383) / 16384 → c.outgoing = [] →
      ∀ (d : State) (emitted : List Effect),
      Emit (commitMessage w k cfg sent cfg.side m phase)
        (effects ++ compatibilityEffects w cfg c [m] ++ messageEffects w k cfg c cfg.side m)
        d emitted →
      StepL w k cfg c (.send m) d emitted
        (committedObs w cfg c cfg.side m)
  | sendFlight (c planned sent : State) (messages : List Body)
      (wireEffects semanticEffects : List Effect) (obs : List Obs) :
      c.failed = false → c.writeClosed = false → c.writeCanceled = false →
      LocalFlightL w k cfg c messages planned semanticEffects obs →
      SendChunks w k cfg c (messages.flatMap w.encode) sent wireEffects →
      wireEffects.length ≤ ((messages.flatMap w.encode).length + 16383) / 16384 →
      c.outgoing = [] →
      ∀ (d : State) (emitted : List Effect),
      Emit (sentFlight c planned sent)
        (wireEffects ++ compatibilityEffects w cfg c messages ++ semanticEffects) d emitted →
      StepL w k cfg c (.sendFlight messages) d emitted obs
  | abortNegotiation (c d : State) (a : UInt8) (effects : List Effect) (obs : List Obs) :
      c.failed = false → LocalAbortAllowed w k cfg c a → AbortL w k cfg c a d effects obs →
      StepL w k cfg c (.abortNegotiation a) d effects obs
  | invalidSelectedBinder (c d : State) (sh : ServerHello) (effects : List Effect) (obs : List Obs) :
      c.failed = false → c.writeClosed = false → cfg.side = .server →
      c.phase = .answerHello → sh.random ≠ w.retryRandom →
      (selectedIndex w sh).isSome →
      Good (commonHelloChecks w k c sh ++ ServerChecks w k cfg c sh) →
      SenderChecks w k cfg c.nowMs c .server (.serverHello sh) →
      ¬ SelectedBinder w k cfg c.nowMs c (helloOf c) sh →
      AbortL w k cfg c 51 d effects obs →
      StepL w k cfg c (.send (.serverHello sh)) d effects obs
  | invalidSelectedBinderFlight (c d : State) (sh : ServerHello) (effects : List Effect)
      (obs : List Obs) :
      c.failed = false → c.writeClosed = false → cfg.side = .server →
      c.phase = .answerHello → sh.random ≠ w.retryRandom →
      (selectedIndex w sh).isSome →
      Good (commonHelloChecks w k c sh ++ ServerChecks w k cfg c sh) →
      SenderChecks w k cfg c.nowMs c .server (.serverHello sh) →
      ¬ SelectedBinder w k cfg c.nowMs c (helloOf c) sh →
      AbortL w k cfg c 51 d effects obs →
      StepL w k cfg c (.sendFlight [.serverHello sh]) d effects obs
  | share (c : State) (group : UInt16) :
      c.failed = false → c.phase = .start ∨ c.phase = .retryHello ∨ c.phase = .answerHello →
      group ∈ cfg.groups →
      StepL w k cfg c (.prepareShare group)
        { c with localShares := c.localShares.filter (fun p => p.1 != group) ++ [(group, k.privateKey group (k.fresh c.randomCounter 64))], randomCounter := c.randomCounter + 1 } [] []
  | application (c d : State) (bytes wire : Bytes) :
      c.failed = false → c.writeClosed = false → c.writeCanceled = false →
      appAllowed cfg c true → SendRecord w k cfg c 23 bytes d wire → c.outgoing = [] →
      StepL w k cfg c (.application bytes) d [.wire wire] [.sendData bytes]
  | earlyApplication (c d : State) (bytes wire : Bytes) :
      c.failed = false → c.writeClosed = false → c.writeCanceled = false →
      earlyAllowed cfg c true → c.earlySent + bytes.length ≤ earlyLimit w cfg c →
      SendRecord w k cfg c 23 bytes d wire → c.outgoing = [] →
      StepL w k cfg c (.earlyApplication bytes)
        { d with earlySent := c.earlySent + bytes.length } [.wire wire] [.sendData bytes]
  | ccs (c : State) :
      c.failed = false → c.writeClosed = false → c.firstHello.isSome ∧ localFinished cfg c = false →
      c.outgoing = [] →
      StepL w k cfg c .changeCipherSpec c [.wire (w.recordBytes ⟨20, 0x0303, [1]⟩)] []
  | close (c d : State) (wire : Bytes) :
      c.failed = false → c.writeClosed = false →
      SendRecord w k cfg c 21 (Tls.alertG.enc ⟨1, 0⟩) d wire → c.outgoing = [] →
      StepL w k cfg c .close { d with writeClosed := true }
        [.wire wire, .closeWrite] [.sendAlert ⟨1, 0⟩, .closeWrite]
  | cancel (c d : State) (wire : Bytes) :
      c.failed = false → c.writeClosed = false → c.writeCanceled = false →
      AlertRoom k cfg c 2 →
      SendRecord w k cfg c 21 (Tls.alertG.enc ⟨1, 90⟩) d wire → c.outgoing = [] →
      StepL w k cfg c .cancel { d with writeCanceled := true } [.wire wire] [.sendAlert ⟨1, 90⟩]
  | cancelClose (c d : State) (wire : Bytes) :
      c.failed = false → c.writeClosed = false → c.writeCanceled = false →
      ¬ AlertRoom k cfg c 2 →
      SendRecord w k cfg c 21 (Tls.alertG.enc ⟨1, 0⟩) d wire → c.outgoing = [] →
      StepL w k cfg c .cancel { d with writeCanceled := true, writeClosed := true }
        [.wire wire, .closeWrite] [.sendAlert ⟨1, 0⟩, .closeWrite]
  | cleanEnd (c : State) :
      c.readClosed = true → StepL w k cfg c .transportEnd c [] []
  | truncatedEnd (c : State) :
      c.readClosed = false → c.failed = false →
      StepL w k cfg c .transportEnd (erase c) [.truncatedEnd, .failed 80, .closeWrite]
        [.fatal, .closeWrite]
  | transportFailure (c : State) :
      StepL w k cfg c .transportFailure (erase c)
        (if c.failed then [] else
          (if c.readClosed then [] else [.truncatedEnd]) ++ [.failed 80, .closeWrite])
        (if c.failed then [] else [.fatal, .closeWrite])
  | internalFailure (c d : State) (effects : List Effect) (obs : List Obs) :
      c.failed = false → AbortL w k cfg c 80 d effects obs →
      StepL w k cfg c .internalFailure d effects obs
  | tick (c : State) (elapsed : Nat) :
      c.nowMs + elapsed < clockLimit →
      StepL w k cfg c (.tick elapsed)
        { c with nowMs := c.nowMs + elapsed, tickets := c.tickets.filter fun p =>
          c.nowMs + elapsed - p.issuedAt ≤ min p.lifetime 604800 * 1000 ∧
          c.nowMs + elapsed - p.authenticationAt ≤ cfg.ticketMaterialLifetime } []
        (tickObs { c with nowMs := c.nowMs + elapsed, tickets := c.tickets.filter fun p =>
          c.nowMs + elapsed - p.issuedAt ≤ min p.lifetime 604800 * 1000 ∧
          c.nowMs + elapsed - p.authenticationAt ≤ cfg.ticketMaterialLifetime })
  | exporter (c : State) (label : Bytes) (context : Option Bytes) (length : Nat) :
      c.failed = false → c.clientFinished = true → c.exporterMaster ≠ [] →
      0 < label.length → label.length + 6 ≤ 255 →
      (∀ b ∈ label, 0 < b.toNat ∧ b.toNat < 128) →
      length ≤ 255 * c.hash.length →
      StepL w k cfg c (.exporter label context length) c
        [.exported (exporter w k c false label context length) false] []
  | earlyExporter (c : State) (label : Bytes) (context : Option Bytes) (length : Nat) :
      c.failed = false → c.earlyExporterMaster ≠ [] → 0 < label.length → label.length + 6 ≤ 255 →
      (∀ b ∈ label, 0 < b.toNat ∧ b.toNat < 128) →
      length ≤ 255 * c.earlyHash.length →
      StepL w k cfg c (.earlyExporter label context length) c
        [.exported (exporter w k c true label context length) true] []
  /-- Section 5.1: the held effects of a send leave in order, at least
  one at a time, with no new sealing and no state change but the queue. -/
  | flush (c : State) (now later : List Effect) :
      c.failed = false → now ≠ [] → c.outgoing = now ++ later →
      StepL w k cfg c .flush { c with outgoing := later } now []

/-! ## The labels add no behavior and miss none -/

section Labels

set_option linter.unusedTactic false

variable {w : Codec} {k : Crypto} {cfg : Config}

theorem AbortL.abort {c d : State} {a : UInt8} {effects : List Effect} {obs : List Obs}
    (h : AbortL w k cfg c a d effects obs) : Abort w k cfg c a d effects := by
  cases h <;> first
    | (apply Abort.alert <;> assumption)
    | (apply Abort.held <;> assumption)
    | (apply Abort.closed <;> assumption)
    | (apply Abort.exhausted <;> assumption)

theorem Abort.label {c d : State} {a : UInt8} {effects : List Effect}
    (h : Abort w k cfg c a d effects) : ∃ obs, AbortL w k cfg c a d effects obs := by
  cases h <;> apply Exists.intro <;> first
    | (apply AbortL.alert <;> assumption)
    | (apply AbortL.held <;> assumption)
    | (apply AbortL.closed <;> assumption)
    | (apply AbortL.exhausted <;> assumption)

/-- Close the premises of a constructor from hypotheses, forgetting labels. -/
local macro "premises" : tactic => `(tactic| first
  | assumption
  | exact AbortL.abort ‹_›)

theorem ConsumeL.consume {c d : State} {bytes : Bytes} {effects : List Effect} {obs : List Obs}
    (h : ConsumeL w k cfg c bytes d effects obs work) : Consume w k cfg c bytes d effects work := by
  induction h <;> first
    | exact Consume.empty _
    | (apply Consume.prefix <;> assumption)
    | (apply Consume.message <;> assumption)
    | (apply Consume.malformed <;> premises)
    | (apply Consume.unknown <;> premises)
    | (apply Consume.rejected <;> premises)
    | (apply Consume.boundary <;> premises)
    | (apply Consume.optional <;> premises)

theorem Consume.label {c d : State} {bytes : Bytes} {effects : List Effect}
    (h : Consume w k cfg c bytes d effects work) : ∃ obs, ConsumeL w k cfg c bytes d effects obs work := by
  induction h
  case empty => exact ⟨_, ConsumeL.empty _⟩
  case «prefix» => apply Exists.intro; (apply ConsumeL.prefix <;> assumption)
  case message =>
    rename_i ih
    obtain ⟨_, tail⟩ := ih
    apply Exists.intro; (apply ConsumeL.message <;> assumption)
  all_goals
    rename_i abort
    obtain ⟨_, abort⟩ := abort.label
    apply Exists.intro
    first
    | (apply ConsumeL.malformed <;> assumption)
    | (apply ConsumeL.unknown <;> assumption)
    | (apply ConsumeL.rejected <;> assumption)
    | (apply ConsumeL.boundary <;> assumption)
    | (apply ConsumeL.optional <;> assumption)

theorem DeliverL.deliver {c d : State} {kind : UInt8} {bytes : Bytes} {effects : List Effect}
    {obs : List Obs} (h : DeliverL w k cfg c kind bytes d effects obs) :
    Deliver w k cfg c kind bytes d effects := by
  cases h <;> first
    | (apply Deliver.handshake <;> first | assumption | exact ConsumeL.consume ‹_›)
    | (apply Deliver.application <;> assumption)
    | (apply Deliver.canceledData <;> assumption)
    | (apply Deliver.closure <;> assumption)
    | (apply Deliver.canceled <;> assumption)
    | (apply Deliver.fatal <;> assumption)
    | (apply Deliver.rejected <;> premises)
    | (apply Deliver.canceledRejected <;> premises)

theorem Deliver.label {c d : State} {kind : UInt8} {bytes : Bytes} {effects : List Effect}
    (h : Deliver w k cfg c kind bytes d effects) :
    ∃ obs, DeliverL w k cfg c kind bytes d effects obs := by
  cases h
  case handshake =>
    rename_i consumed
    obtain ⟨_, consumed⟩ := consumed.label
    apply Exists.intro; (apply DeliverL.handshake <;> assumption)
  case rejected =>
    rename_i abort
    obtain ⟨_, abort⟩ := abort.label
    apply Exists.intro; (apply DeliverL.rejected <;> assumption)
  case canceledRejected =>
    rename_i abort
    obtain ⟨_, abort⟩ := abort.label
    apply Exists.intro; (apply DeliverL.canceledRejected <;> assumption)
  all_goals apply Exists.intro
  all_goals first
    | (apply DeliverL.application <;> assumption)
    | (apply DeliverL.canceledData <;> assumption)
    | (apply DeliverL.closure <;> assumption)
    | (apply DeliverL.canceled <;> assumption)
    | (apply DeliverL.fatal <;> assumption)

theorem ReceiveRecordL.receive {c d : State} {r : TLSPlaintext} {effects : List Effect}
    {obs : List Obs} (h : ReceiveRecordL w k cfg c r d effects obs) :
    ReceiveRecord w k cfg c r d effects := by
  cases h <;> first
    | (apply ReceiveRecord.ccs <;> assumption)
    | (apply ReceiveRecord.plain <;> first | assumption | exact DeliverL.deliver ‹_›)
    | (apply ReceiveRecord.encrypted <;> first | assumption | exact DeliverL.deliver ‹_›)
    | (apply ReceiveRecord.badHeader <;> premises)
    | (apply ReceiveRecord.badMac <;> premises)
    | (apply ReceiveRecord.badInner <;> premises)
    | (apply ReceiveRecord.skip <;> assumption)
    | (apply ReceiveRecord.skipExceeded <;> premises)
    | (apply ReceiveRecord.exhausted <;> premises)

theorem ReceiveRecord.label {c d : State} {r : TLSPlaintext} {effects : List Effect}
    (h : ReceiveRecord w k cfg c r d effects) : ∃ obs, ReceiveRecordL w k cfg c r d effects obs := by
  cases h
  case ccs => apply Exists.intro; (apply ReceiveRecordL.ccs <;> assumption)
  case skip => apply Exists.intro; (apply ReceiveRecordL.skip <;> assumption)
  case plain =>
    rename_i delivered
    obtain ⟨_, delivered⟩ := delivered.label
    apply Exists.intro; (apply ReceiveRecordL.plain <;> assumption)
  case encrypted =>
    rename_i delivered
    obtain ⟨_, delivered⟩ := delivered.label
    apply Exists.intro; (apply ReceiveRecordL.encrypted <;> assumption)
  all_goals
    rename_i abort
    obtain ⟨_, abort⟩ := abort.label
    apply Exists.intro
    first
    | (apply ReceiveRecordL.badHeader <;> assumption)
    | (apply ReceiveRecordL.badMac <;> assumption)
    | (apply ReceiveRecordL.badInner <;> assumption)
    | (apply ReceiveRecordL.skipExceeded <;> assumption)
    | (apply ReceiveRecordL.exhausted <;> assumption)

theorem LocalFlightL.flight {c d : State} {messages : List Body} {effects : List Effect}
    {obs : List Obs} (h : LocalFlightL w k cfg c messages d effects obs) :
    LocalFlight w k cfg c messages d effects := by
  induction h <;> first
    | (apply LocalFlight.last <;> assumption)
    | (apply LocalFlight.more <;> assumption)

theorem LocalFlight.label {c d : State} {messages : List Body} {effects : List Effect}
    (h : LocalFlight w k cfg c messages d effects) :
    ∃ obs, LocalFlightL w k cfg c messages d effects obs := by
  induction h
  case last => apply Exists.intro; (apply LocalFlightL.last <;> assumption)
  case more =>
    rename_i ih
    obtain ⟨_, rest⟩ := ih
    apply Exists.intro; (apply LocalFlightL.more <;> assumption)

theorem StepL.step {c d : State} {input : Input} {effects : List Effect} {obs : List Obs}
    (h : StepL w k cfg c input d effects obs) : Step w k cfg c input d effects := by
  cases h <;> first
    | (apply Step.receive <;> first | assumption | exact ReceiveRecordL.receive ‹_›)
    | (apply Step.malformedRecord <;> premises)
    | (apply Step.ignored <;> assumption)
    | (apply Step.send <;> assumption)
    | (apply Step.sendFlight <;> first | assumption | exact LocalFlightL.flight ‹_›)
    | (apply Step.abortNegotiation <;> premises)
    | (apply Step.invalidSelectedBinder <;> premises)
    | (apply Step.invalidSelectedBinderFlight <;> premises)
    | (apply Step.share <;> assumption)
    | (apply Step.application <;> assumption)
    | (apply Step.earlyApplication <;> assumption)
    | (apply Step.ccs <;> assumption)
    | (apply Step.close <;> assumption)
    | (apply Step.cancel <;> assumption)
    | (apply Step.cancelClose <;> assumption)
    | (apply Step.cleanEnd <;> assumption)
    | (apply Step.truncatedEnd <;> assumption)
    | exact Step.transportFailure _
    | (apply Step.internalFailure <;> premises)
    | exact Step.tick _ _ ‹_›
    | (apply Step.exporter <;> assumption)
    | (apply Step.earlyExporter <;> assumption)
    | (apply Step.flush <;> assumption)

theorem Step.label {c d : State} {input : Input} {effects : List Effect}
    (h : Step w k cfg c input d effects) : ∃ obs, StepL w k cfg c input d effects obs := by
  cases h
  case receive =>
    rename_i received
    obtain ⟨_, received⟩ := received.label
    apply Exists.intro; (apply StepL.receive <;> assumption)
  case sendFlight =>
    obtain ⟨_, flight⟩ := (‹LocalFlight _ _ _ _ _ _ _›).label
    apply Exists.intro; (apply StepL.sendFlight <;> assumption)
  case malformedRecord =>
    rename_i abort
    obtain ⟨_, abort⟩ := abort.label
    apply Exists.intro; (apply StepL.malformedRecord <;> assumption)
  case abortNegotiation =>
    rename_i abort
    obtain ⟨_, abort⟩ := abort.label
    apply Exists.intro; (apply StepL.abortNegotiation <;> assumption)
  case invalidSelectedBinder =>
    rename_i abort
    obtain ⟨_, abort⟩ := abort.label
    apply Exists.intro; (apply StepL.invalidSelectedBinder <;> assumption)
  case invalidSelectedBinderFlight =>
    rename_i abort
    obtain ⟨_, abort⟩ := abort.label
    apply Exists.intro; (apply StepL.invalidSelectedBinderFlight <;> assumption)
  case internalFailure =>
    rename_i abort
    obtain ⟨_, abort⟩ := abort.label
    apply Exists.intro; (apply StepL.internalFailure <;> assumption)
  case transportFailure => exact ⟨_, StepL.transportFailure _⟩
  case tick => exact ⟨_, StepL.tick _ _ ‹_›⟩
  all_goals apply Exists.intro
  all_goals first
    | (apply StepL.ignored <;> assumption)
    | (apply StepL.send <;> assumption)
    | (apply StepL.flush <;> assumption)
    | (apply StepL.share <;> assumption)
    | (apply StepL.application <;> assumption)
    | (apply StepL.earlyApplication <;> assumption)
    | (apply StepL.ccs <;> assumption)
    | (apply StepL.close <;> assumption)
    | (apply StepL.cancel <;> assumption)
    | (apply StepL.cancelClose <;> assumption)
    | (apply StepL.cleanEnd <;> assumption)
    | (apply StepL.truncatedEnd <;> assumption)
    | (apply StepL.exporter <;> assumption)
    | (apply StepL.earlyExporter <;> assumption)

end Labels

/-! ## The protocol trace of a run -/

def Obs.event : Obs → Tls.RuntimeEvent
  | .handshake e => .handshake e
  | .sendData bytes => .sendApplicationData bytes
  | .receiveData => .receiveApplicationData
  | .sendAlert a => .sendAlert a
  | .receiveAlert a => .receiveAlert a
  | .fatal => .fatalError
  | .closeWrite => .closeWrite
  | .peerGroups => .usePeerSupportedGroups
  | .serverName reported => .reportServerName reported
  | .endOfData => .indicateEndOfData
  | .cacheTicket ticket age => .cacheTicket ticket age

/-- The protocol events of one observation at trace position `at_`. Received
application data is given to the application at once: the protocol's receive
event followed by the delivery naming it. -/
def Obs.steps (secrets : List Bytes) (at_ : Nat) : Obs → List Tls.RuntimeStep
  | .receiveData =>
    [⟨.receiveApplicationData, secrets⟩, ⟨.deliverApplicationData at_, secrets⟩]
  | o => [⟨o.event, secrets⟩]

def push (secrets : List Bytes) (tr : List Tls.RuntimeStep) (o : Obs) : List Tls.RuntimeStep :=
  tr ++ o.steps secrets tr.length

def pushAll (secrets : List Bytes) (tr : List Tls.RuntimeStep) (obs : List Obs) :
    List Tls.RuntimeStep :=
  obs.foldl (push secrets) tr

theorem pushAll_nil (secrets : List Bytes) (tr : List Tls.RuntimeStep) :
    pushAll secrets tr [] = tr := rfl

theorem pushAll_cons (secrets : List Bytes) (tr : List Tls.RuntimeStep) (o : Obs)
    (obs : List Obs) : pushAll secrets tr (o :: obs) = pushAll secrets (push secrets tr o) obs := rfl

theorem pushAll_append (secrets : List Bytes) (tr : List Tls.RuntimeStep) (xs ys : List Obs) :
    pushAll secrets tr (xs ++ ys) = pushAll secrets (pushAll secrets tr xs) ys :=
  List.foldl_append

/-- RFC 8446 section 6: the connection secrets a state holds. Ticket PSKs
are left out; their disposal on failure is only a SHOULD. -/
def secretsOf (c : State) : List Bytes :=
  ([c.handshakeSecret, c.masterSecret, c.clientHandshakeSecret, c.serverHandshakeSecret,
    c.clientApplicationSecret, c.serverApplicationSecret, c.exporterMaster,
    c.earlyExporterMaster, c.resumptionMaster, c.read.secret, c.write.secret] ++
   (c.earlyRead.map Traffic.secret).toList ++ (c.earlyWrite.map Traffic.secret).toList ++
   c.localShares.map Prod.snd ++ (c.psk.map Psk.secret).toList).filter fun s => s ≠ []

theorem secretsOf_erase (c : State) : secretsOf (erase c) = [] := by
  simp [secretsOf, TlsEngine.erase]

/-- A run with a labeling of each of its steps. -/
structure LabeledRun (w : Codec) (k : Crypto) (cfg : Config) extends Run w k cfg where
  labels : Nat → List Obs
  labeled : ∀ n, StepL w k cfg (states n) (inputs n) (states (n + 1)) (effects n) (labels n)

/-- Every run has a labeling. -/
theorem Run.labeled {w : Codec} {k : Crypto} {cfg : Config} (r : Run w k cfg) :
    ∃ labeled : LabeledRun w k cfg, labeled.toRun = r := by
  have each := fun n => (r.step n).label
  exact ⟨⟨r, fun n => Classical.choose (each n), fun n => Classical.choose_spec (each n)⟩, rfl⟩

/-- The protocol trace of the first `n` steps. Each event of one step
records the secrets held after that step. -/
def LabeledRun.trace {w : Codec} {k : Crypto} {cfg : Config} (r : LabeledRun w k cfg) :
    Nat → List Tls.RuntimeStep
  | 0 => []
  | n + 1 => pushAll (secretsOf (r.states (n + 1))) (r.trace n) (r.labels n)

/-! ## The early-data parameters a client's first ClientHello fixes -/

/-- RFC 8446 sections 4.2.10 and 4.6.1: the protocol origin of a configured
or received PSK. A ticket keeps its lifetime, age offset and the
max_early_data_size the engine stored for it. -/
def originOf (p : Psk) : Tls.PskOrigin :=
  if p.external then .external p.identity (some p.hash) p.suite p.alpn (decide (0 < p.earlyLimit))
  else .ticket ⟨UInt32.ofNat p.lifetime, p.ageAdd, [], p.identity,
      [⟨42, Tls.u32 (UInt32.ofNat p.earlyLimit)⟩]⟩ 0 p.suite p.alpn
      ((p.certificateChain.head?).getD [])

/-- The protocol's limit on early application data for the first PSK: a
ticket's max_early_data_size, none for an external PSK. -/
def limitOf (p : Psk) : Option UInt32 :=
  if p.external then none else some (UInt32.ofNat p.earlyLimit)

def fromServerOf (cfg : Config) : Bool := decide (cfg.side = .server)

/-- What `RuntimeTraceOk` reads from a first ClientHello: whether this client
offered early data, and with which limit. -/
def fixedBy (w : Codec) (cfg : Config) (ch : ClientHello) : Bool × Option UInt32 :=
  if cfg.side = .client ∧ Tls.HasExt ch.exts 42 then
    (true, (earlyPsk w cfg ch).bind limitOf)
  else (false, none)

/-! ## What a state and its trace agree on -/

abbrev hist (tr : List Tls.RuntimeStep) : List Tls.HandshakeEvent := Tls.runtimeHistory tr

abbrev wireOfTrace (cfg : Config) (tr : List Tls.RuntimeStep) : List Tls.Ev :=
  Tls.runtimeWireEvents (fromServerOf cfg) tr

/-- RFC 8446 sections 4.2.10, 4.2.11 and 4.6.1: what a client's first
ClientHello promises about its PSKs and early data, from `SentHello`. Every
offered identity names the configured PSK `pskByIdentity` finds, and a
resumption PSK's hash is its ticket suite's hash; with early_data, the
first identity's PSK allows early data with a suite the hello offers. -/
def EarlyOffer (w : Codec) (k : Crypto) (cfg : Config) (ch : ClientHello) : Prop :=
  (∀ s ∈ ch.cipherSuites, s ∈ cfg.suites) ∧
  (Has ch.exts 42 → ∃ o p, ExtIs w ch.exts 41 (.offeredPsks o) ∧
    o.identities.head?.map Tls.PskIdentity.identity = some p.identity ∧
    pskByIdentity cfg p.identity = some p ∧
    0 < p.earlyLimit ∧ p.suite ∈ ch.cipherSuites ∧
    (k.suite p.suite).map SuiteInfo.hash = some p.hash) ∧
  (∀ o, ExtIs w ch.exts 41 (.offeredPsks o) →
    ∀ (i : Nat) (identity : PskIdentity), o.identities[i]? = some identity →
      ∃ p, pskByIdentity cfg identity.identity = some p ∧
        (p.external = false → (k.suite p.suite).map SuiteInfo.hash = some p.hash))

/-- RFC 8446 sections 4.1.4 and 4.2.8: what the checks of a
HelloRetryRequest `hrr` established when it answered the first ClientHello
`ch1` (`RetryChecks` and `commonHelloChecks`): its fixed random, its
extensions decode and answer `ch1`, it asks for a change (a group, or a
cookie `ch1` did not carry), a requested group is one `ch1` listed and gave
no share for, and
its suite is one `ch1` offered. The last clause is what `ch1`'s own checks
established when it was sent: its interpreted extensions decode. -/
def RetryFacts (w : Codec) (k : Crypto) (ch1 : ClientHello) (hrr : ServerHello) : Prop :=
  hrr.random = w.retryRandom ∧ Good (extChecks w .hrr hrr.exts (some ch1.exts) true) ∧
  RetryChanges hrr ch1 ∧
  (∀ g, ExtIs w hrr.exts 51 (.selectedGroup g) → grouped w ch1 g ∧ ¬ offered w ch1 g) ∧
  hrr.cipherSuite ∈ ch1.cipherSuites ∧ (k.suite hrr.cipherSuite).isSome ∧
  (∀ e ∈ ch1.exts, interpreted e.etype = true → (w.extension .ch e.etype e.data).isSome)

/-- The phases after the server's Finished and before the client's. -/
def AfterServer (p : Phase) : Prop :=
  p = .clientStart ∨ p = .clientCertificate ∨ p = .clientVerify ∨ p = .clientFinished

/-- A local Finished is somewhere in the wire history. -/
def FinishedIn (ws : List Tls.Ev) : Prop := ∃ r, Tls.Ev.sendHandshake 20 r ∈ ws

/-- The nonces of the server's NewSessionTickets in a history, in order:
the `earlierNonces` that `Tls.SentHandshakeEventOk` reads. -/
def ticketNoncesOf (history : List Tls.HandshakeEvent) : List Bytes :=
  history.filterMap fun prior => match prior.fromServer, prior.body with
    | true, .newSessionTicket t => some t.ticketNonce
    | _, _ => none

/-- Facts of a running connection: the engine's flags against its history. -/
structure Running (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (tr : List Tls.RuntimeStep) : Prop where
  firstHello : c.firstHello = Tls.headHello tr
  hello : c.hello = (Tls.historyClientHellos (hist tr)).getLast?
  sameHello : c.retry = none → c.hello = c.firstHello
  startPhase : c.phase = .start → c.firstHello = none
  retryPhase : c.phase = .retryHello → c.retry.isSome
  noRetry : c.retry = none → ∀ sh, (⟨true, .serverHello sh⟩ : Tls.HandshakeEvent) ∈ hist tr →
    sh.random ≠ w.retryRandom
  retryOk : ∀ hrr, c.retry = some hrr →
    (Tls.historyServerHellos (hist tr)).find? (fun sh => sh.random == w.retryRandom) = some hrr ∧
    ∃ ch1, c.firstHello = some ch1 ∧ RetryFacts w k ch1 hrr
  helloDecodes : ∀ ch, c.hello = some ch → ∀ e ∈ ch.exts, interpreted e.etype = true →
    (w.extension .ch e.etype e.data).isSome
  firstOffer : ∀ ch, c.firstHello = some ch → cfg.side = .client → EarlyOffer w k cfg ch
  earlyOffered : c.earlyOffered = true → ∃ ch, c.hello = some ch ∧ Has ch.exts 42
  ownFinished : TlsEngine.localFinished cfg c = true →
    ∃ v, (⟨fromServerOf cfg, .finished v⟩ : Tls.HandshakeEvent) ∈ hist tr
  clientFinished : c.clientFinished = true → Tls.MainComplete (hist tr)
  serverFinished : c.serverFinished = true →
    ∃ v, (⟨true, .finished v⟩ : Tls.HandshakeEvent) ∈ hist tr
  clientAfterServer : c.clientFinished = true → c.serverFinished = true
  afterServer : AfterServer c.phase → c.serverFinished = true
  helloPhase : c.phase ≠ .start → c.hello.isSome
  connected : c.phase = .connected → c.clientFinished = true
  earlyAccepted : cfg.side = .server → c.earlyAccepted = true → Tls.HistoryEarlyAccepted (hist tr)
  requests : c.clientFinished = false → c.initialRequest = none → Tls.historyRequests (hist tr) = []
  earlyEnded : c.earlyEnded = false →
    (⟨false, .endOfEarlyData⟩ : Tls.HandshakeEvent) ∉ hist tr
  earlyBytes : TlsEngine.localFinished cfg c = false → Tls.earlyAppDataBytes (wireOfTrace cfg tr) = c.earlySent
  earlyNone : (cfg.side = .server ∨ c.hello = none) → c.earlySent = 0
  keyUpdate : c.updatePending = false → ∀ i,
    (wireOfTrace cfg tr)[i]? = some (.recvHandshake 24 (some 1)) →
    ∃ j, i < j ∧ j < (wireOfTrace cfg tr).length ∧
      (wireOfTrace cfg tr)[j]? = some (.sendHandshake 24 (some 0))
  noFinished : TlsEngine.localFinished cfg c = false → ¬ FinishedIn (wireOfTrace cfg tr)
  /-- RFC 8446 section 4.1.2: once the retry is answered, the hello held is
  the second ClientHello, which kept the first hello's fields except those
  the retry may change (`RetryHello`). -/
  retriedHello : ∀ hrr ch1 ch2, c.retry = some hrr → c.firstHello = some ch1 →
    c.phase ≠ .retryHello → c.hello = some ch2 → RetryHello w k cfg ch1 hrr ch2
  /-- RFC 8446 section 4.6.1: a server's nonces are those of the tickets
  it has sent, in order, each "unique across all tickets issued on this
  connection". -/
  serverNonces : cfg.side = .server →
    ticketNoncesOf (hist tr) = c.ticketNonces ∧ c.ticketNonces.Nodup
  /-- RFC 9001 section 8.2: over QUIC the hello held carries
  quic_transport_parameters (`quicChecks`). -/
  helloQuic : ∀ ch, c.hello = some ch → cfg.transport = .quic → Has ch.exts 57

/-- The invariant of a labeled run: the protocol facts of its trace, and
what the engine state says about that trace. -/
structure Agree (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (tr : List Tls.RuntimeStep) : Prop where
  facts : Tls.TraceFacts (fromServerOf cfg) (fixedBy w cfg) tr
  erased : c.failed = true →
    secretsOf c = [] ∧ c.tickets = [] ∧ c.readClosed = true ∧ c.writeClosed = true
  fails : ∀ x ∈ tr, x.event.Fails → c.failed = true
  closeNotify : ∀ x ∈ tr, ∀ a, x.event = .sendAlert a → a.description = 0 → c.writeClosed = true
  closure : ∀ x ∈ tr, ∀ a, x.event = .receiveAlert a → Tls.Alert.IsClosure a.description →
    c.readClosed = true ∨ c.readCanceled = true
  running : c.failed = false → Running w k cfg c tr

theorem Agree.start (w : Codec) (k : Crypto) (cfg : Config) (now : Nat) :
    Agree w k cfg ({ nowMs := now } : State) [] := by
  constructor
  · exact Tls.TraceFacts.nil _ _
  · intro h; cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _
    exact {
      firstHello := rfl
      hello := rfl
      sameHello := fun _ => rfl
      startPhase := fun _ => rfl
      retryPhase := fun h => by cases h
      noRetry := fun _ _ h => by simp [hist, Tls.runtimeHistory] at h
      retryOk := fun _ h => by cases h
      retriedHello := fun _ _ _ h => by cases h
      serverNonces := fun _ => ⟨rfl, List.nodup_nil⟩
      helloQuic := fun _ h => by cases h
      helloDecodes := fun _ h => by cases h
      firstOffer := fun _ h => by cases h
      earlyOffered := fun h => by cases h
      ownFinished := fun h => by simp [TlsEngine.localFinished] at h
      clientFinished := fun h => by cases h
      serverFinished := fun h => by cases h
      clientAfterServer := fun h => by cases h
      afterServer := fun h => by rcases h with h | h | h | h <;> cases h
      helloPhase := fun h => absurd rfl h
      connected := fun h => by cases h
      earlyAccepted := fun _ h => by cases h
      requests := fun _ _ => rfl
      earlyEnded := fun _ h => by simp [hist, Tls.runtimeHistory] at h
      earlyBytes := fun _ => rfl
      earlyNone := fun _ => rfl
      keyUpdate := fun _ _ h => by simp [wireOfTrace, Tls.runtimeWireEvents] at h
      noFinished := fun _ ⟨_, h⟩ => by simp [wireOfTrace, Tls.runtimeWireEvents] at h }

/-! ## Reading the trace -/

theorem mem_wire {cfg : Config} {tr : List Tls.RuntimeStep} {ev : Tls.Ev}
    (member : ev ∈ wireOfTrace cfg tr) (notDeliver : ∀ r, ev ≠ .deliver r) :
    ∃ x ∈ tr, x.event.wireEvent (fromServerOf cfg) = some ev := by
  unfold wireOfTrace Tls.runtimeWireEvents at member
  obtain ⟨x, mem, h⟩ := List.mem_filterMap.mp member
  refine ⟨x, mem, ?_⟩
  split at h
  · cases h
    exact absurd rfl (notDeliver _)
  · exact h

theorem wire_source {cfg : Config} {tr : List Tls.RuntimeStep} {ev : Tls.Ev} {i : Nat}
    (h : (wireOfTrace cfg tr)[i]? = some ev) (notDeliver : ∀ r, ev ≠ .deliver r) :
    ∃ x ∈ tr, x.event.wireEvent (fromServerOf cfg) = some ev :=
  mem_wire (List.mem_of_getElem? h) notDeliver

theorem wireEvent_sendAlert {fs : Bool} {e : Tls.RuntimeEvent} {a : Tls.AlertMsg}
    (h : e.wireEvent fs = some (.sendAlert a)) : e = .sendAlert a := by
  cases e <;> simp [Tls.RuntimeEvent.wireEvent] at h ⊢
  case handshake m =>
    split at h
    · cases h
    · split at h <;> (try split at h) <;> cases h
  all_goals exact h

theorem wireEvent_recvAlert {fs : Bool} {e : Tls.RuntimeEvent} {a : Tls.AlertMsg}
    (h : e.wireEvent fs = some (.recvAlert a)) : e = .receiveAlert a := by
  cases e <;> simp [Tls.RuntimeEvent.wireEvent] at h ⊢
  case handshake m =>
    split at h
    · cases h
    · split at h <;> (try split at h) <;> cases h
  all_goals exact h

theorem wireEvent_fatal {fs : Bool} {e : Tls.RuntimeEvent}
    (h : e.wireEvent fs = some .fatalError) : e = .fatalError := by
  cases e <;> simp [Tls.RuntimeEvent.wireEvent] at h ⊢
  case handshake m =>
    split at h
    · cases h
    · split at h <;> (try split at h) <;> cases h

/-- A running endpoint's wire history holds no error alert and no fatal
error, and a sent close_notify means its write side is closed. -/
theorem Agree.wire_clean {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {tr : List Tls.RuntimeStep} (agree : Agree w k cfg c tr) (running : c.failed = false) :
    (∀ (i : Nat) (a : Tls.AlertMsg), (wireOfTrace cfg tr)[i]? = some (.sendAlert a) →
      Tls.Alert.IsError a.description → False) ∧
    (∀ (i : Nat) (a : Tls.AlertMsg), (wireOfTrace cfg tr)[i]? = some (.recvAlert a) →
      Tls.Alert.IsError a.description → False) ∧
    (∀ i : Nat, (wireOfTrace cfg tr)[i]? = some .fatalError → False) ∧
    (∀ (i : Nat) (a : Tls.AlertMsg), (wireOfTrace cfg tr)[i]? = some (.sendAlert a) →
      a.description = Tls.Alert.closeNotify → c.writeClosed = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i a h err
    obtain ⟨x, mem, ev⟩ := wire_source h (by intro r h'; cases h')
    have := agree.fails x mem (by rw [wireEvent_sendAlert ev]; exact err)
    simp [running] at this
  · intro i a h err
    obtain ⟨x, mem, ev⟩ := wire_source h (by intro r h'; cases h')
    have := agree.fails x mem (by rw [wireEvent_recvAlert ev]; exact err)
    simp [running] at this
  · intro i h
    obtain ⟨x, mem, ev⟩ := wire_source h (by intro r h'; cases h')
    have := agree.fails x mem (by rw [wireEvent_fatal ev]; trivial)
    simp [running] at this
  · intro i a h close
    obtain ⟨x, mem, ev⟩ := wire_source h (by intro r h'; cases h')
    exact agree.closeNotify x mem a (wireEvent_sendAlert ev) close

/-! ## Appending to a trace -/

theorem wireOfTrace_snoc {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {tr : List Tls.RuntimeStep} (agree : Agree w k cfg c tr) (x : Tls.RuntimeStep) :
    wireOfTrace cfg (tr ++ [x]) =
      wireOfTrace cfg tr ++ (Tls.wireOf (fromServerOf cfg) (tr ++ [x]) x).toList :=
  Tls.runtimeWireEvents_snoc _ x agree.facts.ordered


theorem earlyAppDataBytes_quiet : ∀ (ws : List Tls.Ev),
    (∀ ev ∈ ws, ∀ n, ev ≠ .sendApplicationData n) → Tls.earlyAppDataBytes ws = 0
  | [], _ => rfl
  | ev :: rest, quiet => by
    have tail := earlyAppDataBytes_quiet rest fun e m => quiet e (List.mem_cons_of_mem _ m)
    cases ev with
    | sendHandshake t r =>
      simp only [Tls.earlyAppDataBytes]
      split <;> simp [tail]
    | sendApplicationData n => exact absurd rfl (quiet _ List.mem_cons_self n)
    | _ => simpa [Tls.earlyAppDataBytes] using tail

theorem earlyAppDataBytes_append : ∀ (ws ws' : List Tls.Ev),
    Tls.earlyAppDataBytes (ws ++ ws') =
      Tls.earlyAppDataBytes ws + (if FinishedIn ws then 0 else Tls.earlyAppDataBytes ws')
  | [], ws' => by simp [FinishedIn, Tls.earlyAppDataBytes]
  | ev :: rest, ws' => by
    have ih := earlyAppDataBytes_append rest ws'
    cases ev with
    | sendHandshake t r =>
      by_cases fin : t = Tls.HsType.finished
      · subst fin
        have this : FinishedIn (.sendHandshake Tls.HsType.finished r :: rest) := ⟨r, List.mem_cons_self⟩
        simp only [List.cons_append, Tls.earlyAppDataBytes, this, ite_true]

      · have same : FinishedIn (.sendHandshake t r :: rest) ↔ FinishedIn rest := by
          constructor
          · rintro ⟨r', mem⟩
            rcases List.mem_cons.mp mem with eq | mem
            · cases eq; exact absurd rfl fin
            · exact ⟨r', mem⟩
          · rintro ⟨r', mem⟩; exact ⟨r', List.mem_cons_of_mem _ mem⟩
        simp only [List.cons_append, Tls.earlyAppDataBytes, fin, ite_false, ih]
        simp [same]
    | sendApplicationData n =>
      have same : FinishedIn (.sendApplicationData n :: rest) ↔ FinishedIn rest := by
        constructor
        · rintro ⟨r', mem⟩
          rcases List.mem_cons.mp mem with eq | mem
          · cases eq
          · exact ⟨r', mem⟩
        · rintro ⟨r', mem⟩; exact ⟨r', List.mem_cons_of_mem _ mem⟩
      simp only [List.cons_append, Tls.earlyAppDataBytes, ih, same]
      omega
    | _ =>
      have same : ∀ e, (∀ t r, e ≠ Tls.Ev.sendHandshake t r) →
          (FinishedIn (e :: rest) ↔ FinishedIn rest) := by
        intro e not
        constructor
        · rintro ⟨r', mem⟩
          rcases List.mem_cons.mp mem with eq | mem
          · exact absurd eq.symm (not _ _)
          · exact ⟨r', mem⟩
        · rintro ⟨r', mem⟩; exact ⟨r', List.mem_cons_of_mem _ mem⟩
      first
      | (simp only [List.cons_append, Tls.earlyAppDataBytes, ih]
         rw [same _ (by intro t r h; cases h)])

/-- Engine fields the invariant reads, apart from failure bookkeeping. -/
structure SameView (c d : State) : Prop where
  failed : d.failed = c.failed
  readClosed : d.readClosed = c.readClosed
  readCanceled : d.readCanceled = c.readCanceled
  writeClosed : d.writeClosed = c.writeClosed
  firstHello : d.firstHello = c.firstHello
  hello : d.hello = c.hello
  retry : d.retry = c.retry
  phase : d.phase = c.phase
  earlyOffered : d.earlyOffered = c.earlyOffered
  serverFinished : d.serverFinished = c.serverFinished
  clientFinished : d.clientFinished = c.clientFinished
  earlyAccepted : d.earlyAccepted = c.earlyAccepted
  initialRequest : d.initialRequest = c.initialRequest
  earlyEnded : d.earlyEnded = c.earlyEnded
  earlySent : d.earlySent = c.earlySent
  updatePending : d.updatePending = c.updatePending
  ticketNonces : d.ticketNonces = c.ticketNonces

/-- The engine fields `Running` reads. -/
structure RunView (c d : State) : Prop where
  firstHello : d.firstHello = c.firstHello
  hello : d.hello = c.hello
  retry : d.retry = c.retry
  phase : d.phase = c.phase
  earlyOffered : d.earlyOffered = c.earlyOffered
  serverFinished : d.serverFinished = c.serverFinished
  clientFinished : d.clientFinished = c.clientFinished
  earlyAccepted : d.earlyAccepted = c.earlyAccepted
  initialRequest : d.initialRequest = c.initialRequest
  earlyEnded : d.earlyEnded = c.earlyEnded
  updatePending : d.updatePending = c.updatePending
  ticketNonces : d.ticketNonces = c.ticketNonces

theorem SameView.run {c d : State} (v : SameView c d) : RunView c d :=
  ⟨v.firstHello, v.hello, v.retry, v.phase, v.earlyOffered, v.serverFinished, v.clientFinished,
    v.earlyAccepted, v.initialRequest, v.earlyEnded, v.updatePending, v.ticketNonces⟩

theorem Running.runView {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {tr : List Tls.RuntimeStep} (run : Running w k cfg c tr) (v : RunView c d)
    (sent : d.earlySent = c.earlySent) :
    Running w k cfg d tr := by
  have lf : TlsEngine.localFinished cfg d = TlsEngine.localFinished cfg c := by
    simp [TlsEngine.localFinished, v.serverFinished, v.clientFinished]
  exact {
    firstHello := v.firstHello ▸ run.firstHello
    hello := v.hello ▸ run.hello
    sameHello := by rw [v.retry, v.hello, v.firstHello]; exact run.sameHello
    startPhase := by rw [v.phase, v.firstHello]; exact run.startPhase
    retryPhase := by rw [v.phase, v.retry]; exact run.retryPhase
    noRetry := by rw [v.retry]; exact run.noRetry
    retryOk := by rw [v.retry, v.firstHello]; exact run.retryOk
    retriedHello := by rw [v.retry, v.firstHello, v.phase, v.hello]; exact run.retriedHello
    serverNonces := by rw [v.ticketNonces]; exact run.serverNonces
    helloDecodes := by rw [v.hello]; exact run.helloDecodes
    helloQuic := by rw [v.hello]; exact run.helloQuic
    firstOffer := by rw [v.firstHello]; exact run.firstOffer
    earlyOffered := by rw [v.earlyOffered, v.hello]; exact run.earlyOffered
    ownFinished := by rw [lf]; exact run.ownFinished
    clientFinished := by rw [v.clientFinished]; exact run.clientFinished
    serverFinished := by rw [v.serverFinished]; exact run.serverFinished
    clientAfterServer := by rw [v.clientFinished, v.serverFinished]; exact run.clientAfterServer
    afterServer := by rw [v.phase, v.serverFinished]; exact run.afterServer
    helloPhase := by rw [v.phase, v.hello]; exact run.helloPhase
    connected := by rw [v.phase, v.clientFinished]; exact run.connected
    earlyAccepted := by rw [v.earlyAccepted]; exact run.earlyAccepted
    requests := by rw [v.clientFinished, v.initialRequest]; exact run.requests
    earlyEnded := by rw [v.earlyEnded]; exact run.earlyEnded
    earlyBytes := by rw [lf, sent]; exact run.earlyBytes
    earlyNone := by rw [v.hello, sent]; exact run.earlyNone
    keyUpdate := by rw [v.updatePending]; exact run.keyUpdate
    noFinished := by rw [lf]; exact run.noFinished }

theorem Running.sameView {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {tr : List Tls.RuntimeStep} (run : Running w k cfg c tr) (v : SameView c d) :
    Running w k cfg d tr :=
  run.runView v.run v.earlySent

theorem Agree.sameView {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {tr : List Tls.RuntimeStep} (agree : Agree w k cfg c tr) (v : SameView c d)
    (erased : d.failed = true →
      secretsOf d = [] ∧ d.tickets = [] ∧ d.readClosed = true ∧ d.writeClosed = true) :
    Agree w k cfg d tr :=
  ⟨agree.facts, erased, fun x m f => v.failed ▸ agree.fails x m f,
    fun x m a e z => v.writeClosed ▸ agree.closeNotify x m a e z,
    fun x m a e z => by rw [v.readClosed, v.readCanceled]; exact agree.closure x m a e z,
    fun running => (agree.running (v.failed ▸ running)).sameView v⟩

/-- Holding effects (RFC 8446 section 5.1) changes nothing `Agree` reads. -/
theorem Agree.held {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {tr : List Tls.RuntimeStep} (agree : Agree w k cfg c tr) (later : List Effect) :
    Agree w k cfg { c with outgoing := later } tr :=
  agree.sameView ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    agree.erased

/-- A failed state agrees with any trace whose protocol facts hold. -/
theorem Agree.erase {w : Codec} {k : Crypto} {cfg : Config} (c : State)
    {tr : List Tls.RuntimeStep} (facts : Tls.TraceFacts (fromServerOf cfg) (fixedBy w cfg) tr) :
    Agree w k cfg (erase c) tr :=
  ⟨facts, fun _ => ⟨secretsOf_erase c, rfl, rfl, rfl⟩, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => Or.inl rfl, fun h => by cases h⟩

/-- Appending events that are not handshake messages, early-countable
application data or update requests keeps the running facts. -/
theorem Running.extend {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {tr tr' : List Tls.RuntimeStep} (run : Running w k cfg c tr) (same : hist tr' = hist tr)
    (ws : List Tls.Ev) (grown : wireOfTrace cfg tr' = wireOfTrace cfg tr ++ ws)
    (quiet : ∀ ev ∈ ws, (∀ n, ev ≠ .sendApplicationData n) ∧
      ev ≠ .recvHandshake 24 (some 1) ∧ ∀ r, ev ≠ .sendHandshake 20 r) :
    Running w k cfg c tr' := by
  have head : Tls.headHello tr' = Tls.headHello tr := by
    unfold Tls.headHello; rw [show Tls.runtimeHistory tr' = Tls.runtimeHistory tr from same]
  exact {
    firstHello := head ▸ run.firstHello
    hello := same ▸ run.hello
    sameHello := run.sameHello
    startPhase := run.startPhase
    retryPhase := run.retryPhase
    noRetry := same ▸ run.noRetry
    retryOk := same ▸ run.retryOk
    retriedHello := run.retriedHello
    serverNonces := same ▸ run.serverNonces
    helloDecodes := run.helloDecodes
    helloQuic := run.helloQuic
    firstOffer := run.firstOffer
    earlyOffered := run.earlyOffered
    ownFinished := same ▸ run.ownFinished
    clientFinished := same ▸ run.clientFinished
    serverFinished := same ▸ run.serverFinished
    clientAfterServer := run.clientAfterServer
    afterServer := run.afterServer
    helloPhase := run.helloPhase
    connected := run.connected
    earlyAccepted := same ▸ run.earlyAccepted
    requests := same ▸ run.requests
    earlyEnded := same ▸ run.earlyEnded
    earlyBytes := by
      intro notFinished
      rw [grown, earlyAppDataBytes_append, earlyAppDataBytes_quiet ws (fun ev m => (quiet ev m).1)]
      simp only [ite_self, Nat.add_zero]
      exact run.earlyBytes notFinished
    earlyNone := run.earlyNone
    keyUpdate := by
      intro pending i h
      rw [grown] at h ⊢
      rcases Nat.lt_or_ge i (wireOfTrace cfg tr).length with lt | ge
      · rw [List.getElem?_append_left lt] at h
        obtain ⟨j, ij, jl, hj⟩ := run.keyUpdate pending i h
        exact ⟨j, ij, by simp; omega, by rw [List.getElem?_append_left jl]; exact hj⟩
      · rw [List.getElem?_append_right ge] at h
        exact absurd (List.mem_of_getElem? h) fun m => (quiet _ m).2.1 rfl
    noFinished := by
      intro nf
      rw [grown]
      rintro ⟨r, mem⟩
      rcases List.mem_append.mp mem with m | m
      · exact run.noFinished nf ⟨r, m⟩
      · exact (quiet _ m).2.2 r rfl }

/-! ## One event at a time -/

theorem runtimeLocal_plain {fs tc : Bool} {client : Tls.ClientPolicy} {tr : List Tls.RuntimeStep}
    {x : Tls.RuntimeStep}
    (kind : x.event = .sendApplicationData [] ∨ (∃ b, x.event = .sendApplicationData b) ∨
      x.event = .receiveApplicationData ∨ (∃ a, x.event = .sendAlert a) ∨
      (∃ a, x.event = .receiveAlert a) ∨ x.event = .fatalError ∨ x.event = .closeWrite)
    (secrets : (∃ prior ∈ (tr ++ [x]).take (tr.length + 1), prior.event.Fails) →
      x.retainedConnectionSecrets = []) :
    Tls.RuntimeLocal fs tc client (tr ++ [x]) tr.length x := by
  unfold Tls.RuntimeLocal
  refine ⟨secrets, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rcases kind with h | ⟨_, h⟩ | h | ⟨_, h⟩ | ⟨_, h⟩ | h | h <;> simp [h]

/-- The single protocol event of an observation other than received data. -/
theorem push_single (secrets : List Bytes) (tr : List Tls.RuntimeStep) (o : Obs)
    (notData : o ≠ .receiveData) : push secrets tr o = tr ++ [⟨o.event, secrets⟩] := by
  cases o <;> first | rfl | exact absurd rfl notData

/-- Appending to a trace with no failure, under a clean state. -/
theorem no_fails_of_running {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {tr : List Tls.RuntimeStep} (agree : Agree w k cfg c tr) (running : c.failed = false) :
    ∀ x ∈ tr, ¬ x.event.Fails := by
  intro x m f
  have := agree.fails x m f
  simp [running] at this

theorem fails_snoc_iff {tr : List Tls.RuntimeStep} {x : Tls.RuntimeStep}
    (clean : ∀ y ∈ tr, ¬ y.event.Fails) :
    (∃ prior ∈ (tr ++ [x]).take (tr.length + 1), prior.event.Fails) → x.event.Fails := by
  rintro ⟨prior, m, f⟩
  rw [List.take_of_length_le (by simp)] at m
  rcases List.mem_append.mp m with m | m
  · exact absurd f (clean prior m)
  · simp at m; subst m; exact f

/-- An event whose wire projection is plain. -/
theorem wireOf_plain {fs : Bool} {tr : List Tls.RuntimeStep} {x : Tls.RuntimeStep}
    (notDeliver : ∀ r, x.event ≠ .deliverApplicationData r) :
    Tls.wireOf fs tr x = x.event.wireEvent fs := by
  unfold Tls.wireOf
  split
  · rename_i r h; exact absurd h (notDeliver r)
  · rfl

/-! ## Wire rules for each kind of event -/

/-- No error alert and no fatal error so far. -/
def CleanWire (ws : List Tls.Ev) : Prop :=
  (∀ (i : Nat) (a : Tls.AlertMsg), ws[i]? = some (.sendAlert a) → ¬ Tls.Alert.IsError a.description) ∧
  (∀ (i : Nat) (a : Tls.AlertMsg), ws[i]? = some (.recvAlert a) → ¬ Tls.Alert.IsError a.description) ∧
  (∀ i : Nat, ws[i]? ≠ some .fatalError)

/-- No close_notify sent so far. -/
def OpenWire (ws : List Tls.Ev) : Prop :=
  ∀ (i : Nat) (a : Tls.AlertMsg), ws[i]? = some (.sendAlert a) → a.description ≠ Tls.Alert.closeNotify

theorem Agree.cleanWire {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {tr : List Tls.RuntimeStep} (agree : Agree w k cfg c tr) (running : c.failed = false) :
    CleanWire (wireOfTrace cfg tr) := by
  obtain ⟨s, r, f, _⟩ := agree.wire_clean running
  exact ⟨fun i a h e => s i a h e, fun i a h e => r i a h e, fun i h => f i h⟩

theorem Agree.openWire {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {tr : List Tls.RuntimeStep} (agree : Agree w k cfg c tr) (running : c.failed = false)
    (open_ : c.writeClosed = false) : OpenWire (wireOfTrace cfg tr) := by
  intro i a h close
  have := (agree.wire_clean running).2.2.2 i a h close
  simp [open_] at this

/-- What the old trace already gives a quiet event: the early-data limit. -/
theorem limit_quiet {e : Bool} {l : Option UInt32} {ws : List Tls.Ev} {ev : Tls.Ev}
    (old : Tls.TraceOk e l ws) (quiet : ∀ n, ev ≠ .sendApplicationData n) :
    ∀ m : UInt32, l = some m → Tls.earlyAppDataBytes (ws ++ [ev]) ≤ m.toNat := by
  intro m h
  rw [earlyAppDataBytes_append, earlyAppDataBytes_quiet [ev] (by simpa using quiet)]
  simp only [ite_self, Nat.add_zero]
  exact old.2.2.2.2.2.2.2.2.2.1 m h

/-- An event that is not a send, not a close and not a delivery, on a clean
history: received handshake messages and data, received alerts, a fatal
error. -/
theorem wireAllowed_passive {e : Bool} {l : Option UInt32} {ws : List Tls.Ev} {ev : Tls.Ev}
    (old : Tls.TraceOk e l ws) (clean : CleanWire ws)
    (passive : ¬ ev.IsSend) (notClose : ev ≠ .closeWrite) (notDeliver : ∀ r, ev ≠ .deliver r)
    (quiet : ∀ n, ev ≠ .sendApplicationData n)
    (notOwn : ∀ t r, ev ≠ .sendHandshake t r) :
    Tls.WireAllowed e l ws ev := by
  refine ⟨fun i a h err => absurd err (clean.1 i a h), fun i a h err => absurd err (clean.2.1 i a h),
    fun _ _ _ _ => passive, fun h => absurd h notClose, fun i h => absurd h (clean.2.2 i),
    fun r h => absurd h (notDeliver r), fun a h => ?_, fun n h => absurd h (quiet n),
    limit_quiet old quiet, fun r h => absurd h (notOwn _ _), fun n h => absurd h (quiet n),
    fun t r h => absurd h (notOwn _ _), notOwn _ _⟩
  subst h; exact absurd trivial passive

/-- A close after a reason to close. -/
theorem wireAllowed_close {e : Bool} {l : Option UInt32} {ws : List Tls.Ev}
    (old : Tls.TraceOk e l ws)
    (reason : (∃ i, i < ws.length ∧ ws[i]? = some .fatalError) ∨
      ∃ i a, i < ws.length ∧
        ((ws[i]? = some (.sendAlert a) ∧
          (a.description = Tls.Alert.closeNotify ∨ Tls.Alert.IsError a.description)) ∨
         (ws[i]? = some (.recvAlert a) ∧ Tls.Alert.IsError a.description))) :
    Tls.WireAllowed e l ws .closeWrite := by
  refine ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ h => h, fun _ => reason,
    fun _ _ => Or.inl rfl, fun r h => (by cases h), fun a h => (by cases h), fun n h => (by cases h),
    limit_quiet old (by intro n h; cases h), fun r h => (by cases h), fun n h => (by cases h),
    fun t r h => (by cases h), (by intro h; cases h)⟩

/-- An alert this endpoint sends on a clean, open history. -/
theorem wireAllowed_sendAlert {e : Bool} {l : Option UInt32} {ws : List Tls.Ev} {a : Tls.AlertMsg}
    (old : Tls.TraceOk e l ws) (clean : CleanWire ws) (open_ : OpenWire ws)
    (ok : Tls.AlertSendOk a) :
    Tls.WireAllowed e l ws (.sendAlert a) := by
  refine ⟨fun i a h err => absurd err (clean.1 i a h), fun i a h err => absurd err (clean.2.1 i a h),
    fun i a' h close => absurd close (open_ i a' h), fun h => (by cases h),
    fun i h => absurd h (clean.2.2 i), fun r h => (by cases h), fun a' h => (by cases h; exact ok),
    fun n h => (by cases h), limit_quiet old (by intro n h; cases h), fun r h => (by cases h),
    fun n h => (by cases h), fun t r h => (by cases h), (by intro h; cases h)⟩

/-- The error alert of an abort, right after its fatal error. -/
theorem wireAllowed_abortAlert {e : Bool} {l : Option UInt32} {ws : List Tls.Ev} {a : UInt8}
    (old : Tls.TraceOk e l ws) (clean : CleanWire ws) (open_ : OpenWire ws)
    (error : Tls.Alert.IsError a) :
    Tls.WireAllowed e l (ws ++ [.fatalError]) (.sendAlert ⟨2, a⟩) := by
  have get : ∀ (i : Nat) (ev : Tls.Ev), (ws ++ [Tls.Ev.fatalError])[i]? = some ev →
      ws[i]? = some ev ∨ ev = Tls.Ev.fatalError := by
    intro i ev h
    rcases Tls.getElem?_snoc h with ⟨_, h⟩ | ⟨_, rfl⟩
    · exact Or.inl h
    · exact Or.inr rfl
  refine ⟨?_, ?_, ?_, fun h => (by cases h), fun _ _ => Or.inr ⟨_, rfl, error⟩, fun r h => (by cases h),
    ?_, fun n h => (by cases h), ?_, fun r h => (by cases h), fun n h => (by cases h),
    fun t r h => (by cases h), (by intro h; cases h)⟩
  · intro i b h err
    rcases get i _ h with h | h
    · exact absurd err (clean.1 i b h)
    · cases h
  · intro i b h err
    rcases get i _ h with h | h
    · exact absurd err (clean.2.1 i b h)
    · cases h
  · intro i b h close
    rcases get i _ h with h | h
    · exact absurd close (open_ i b h)
    · cases h
  · intro b h
    cases h
    refine ⟨fun _ => rfl, Or.inr rfl⟩
  · intro m h
    rw [earlyAppDataBytes_append, earlyAppDataBytes_append, earlyAppDataBytes_quiet [_]
      (by intro ev m n h; simp at m; subst m; cases h), earlyAppDataBytes_quiet [_]
      (by intro ev m n h; simp at m; subst m; cases h)]
    simp only [ite_self, Nat.add_zero]
    exact old.2.2.2.2.2.2.2.2.2.1 m h

/-! ## Pushing observations -/

/-- One observation other than received data, given its own clause and its
wire rule against the old wire history. -/
theorem _root_.Tls.TraceFacts.pushPlain {cfg : Config} {fixed : ClientHello → Bool × Option UInt32}
    {tr : List Tls.RuntimeStep} (facts : Tls.TraceFacts (fromServerOf cfg) fixed tr)
    (s : List Bytes) (o : Obs) (notData : o ≠ .receiveData)
    (notDeliver : ∀ r, o.event ≠ .deliverApplicationData r)
    (local_ : ∀ tc client, Tls.RuntimeLocal (fromServerOf cfg) tc client
      (tr ++ [⟨o.event, s⟩]) tr.length ⟨o.event, s⟩)
    (wire : ∀ early limit, Tls.Compat early limit fixed (tr ++ [⟨o.event, s⟩]) →
      Tls.TraceOk early limit (Tls.runtimeWireEvents (fromServerOf cfg) tr) →
      ∀ ev, o.event.wireEvent (fromServerOf cfg) = some ev →
        Tls.WireAllowed early limit (Tls.runtimeWireEvents (fromServerOf cfg) tr) ev) :
    Tls.TraceFacts (fromServerOf cfg) fixed (push s tr o) := by
  rw [push_single s tr o notData]
  refine facts.snoc local_ (fun r h => absurd h (notDeliver r)) ?_
  intro early limit compat ev h
  rw [wireOf_plain (by simpa using notDeliver)] at h
  exact wire early limit compat (facts.wire early limit compat.of_snoc) ev h

theorem wireOfTrace_push {cfg : Config} {fixed : ClientHello → Bool × Option UInt32}
    {tr : List Tls.RuntimeStep} (facts : Tls.TraceFacts (fromServerOf cfg) fixed tr)
    (s : List Bytes) (o : Obs) (notData : o ≠ .receiveData)
    (notDeliver : ∀ r, o.event ≠ .deliverApplicationData r) :
    wireOfTrace cfg (push s tr o) =
      wireOfTrace cfg tr ++ (o.event.wireEvent (fromServerOf cfg)).toList := by
  rw [push_single s tr o notData]
  unfold wireOfTrace
  rw [Tls.runtimeWireEvents_snoc _ _ facts.ordered, wireOf_plain (by simpa using notDeliver)]

theorem hist_push (s : List Bytes) (tr : List Tls.RuntimeStep) (o : Obs)
    (notData : o ≠ .receiveData) :
    hist (push s tr o) = hist tr ++ (match o with | .handshake e => [e] | _ => []) := by
  rw [push_single s tr o notData]
  unfold hist
  rw [Tls.runtimeHistory_snoc]
  cases o <;> rfl

/-- RFC 8446 section 6.2: a fatal abort appends the fatal error, the error
alert when it can still be sent, and the write close, and ends erased. -/
theorem AbortL.agree {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {a : UInt8}
    {effects : List Effect} {obs : List Obs} {tr : List Tls.RuntimeStep}
    (agree : Agree w k cfg c tr) (running : c.failed = false) (error : Tls.Alert.IsError a)
    (abort : AbortL w k cfg c a d effects obs) :
    d = erase c ∧ Agree w k cfg d (pushAll [] tr obs) := by
  have clean := agree.cleanWire running
  have noFail := no_fails_of_running agree running
  have plainLocal : ∀ (tr' : List Tls.RuntimeStep) (o : Obs), (o = .fatal ∨ o = .closeWrite ∨
      ∃ b, o = .sendAlert b) → ∀ tc client, Tls.RuntimeLocal (fromServerOf cfg) tc client
        (tr' ++ [⟨o.event, []⟩]) tr'.length ⟨o.event, []⟩ := by
    intro tr' o kind tc client
    apply runtimeLocal_plain _ (fun _ => rfl)
    rcases kind with rfl | rfl | ⟨b, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩)))
  have fatalFacts := agree.facts.pushPlain [] .fatal (by intro h; cases h) (by intro r h; cases h)
    (plainLocal tr .fatal (Or.inl rfl)) (by
      intro early limit _ old ev h
      cases h
      exact wireAllowed_passive old clean (fun h => h) (by intro h; cases h) (by intro r h; cases h)
        (by intro n h; cases h) (by intro t r h; cases h))
  have fatalWire := wireOfTrace_push agree.facts [] .fatal (by intro h; cases h)
    (by intro r h; cases h)
  have fatalAt : (wireOfTrace cfg (push [] tr .fatal))[(wireOfTrace cfg tr).length]? =
      some .fatalError := by
    rw [fatalWire]; simp [Obs.event, Tls.RuntimeEvent.wireEvent]
  have fatalLength : (wireOfTrace cfg tr).length < (wireOfTrace cfg (push [] tr .fatal)).length := by
    rw [fatalWire]; simp [Obs.event, Tls.RuntimeEvent.wireEvent]
  have compatTr : ∀ {early limit} (o1 o2 : Obs), o1 ≠ .receiveData → o2 ≠ .receiveData →
      Tls.Compat early limit (fixedBy w cfg) (push [] (push [] tr o1) o2) →
      Tls.Compat early limit (fixedBy w cfg) tr := by
    intro early limit o1 o2 n1 n2 compat
    rw [push_single _ _ _ n2, push_single _ _ _ n1] at compat
    exact compat.of_snoc.of_snoc
  have compat1 : ∀ {early limit} (o1 : Obs), o1 ≠ .receiveData →
      Tls.Compat early limit (fixedBy w cfg) (push [] tr o1) →
      Tls.Compat early limit (fixedBy w cfg) tr := by
    intro early limit o1 n1 compat
    rw [push_single _ _ _ n1] at compat
    exact compat.of_snoc
  have closeAfter : ∀ (tr' : List Tls.RuntimeStep),
      Tls.TraceFacts (fromServerOf cfg) (fixedBy w cfg) tr' →
      (∃ i, i < (wireOfTrace cfg tr').length ∧ (wireOfTrace cfg tr')[i]? = some .fatalError) →
      Tls.TraceFacts (fromServerOf cfg) (fixedBy w cfg) (push [] tr' .closeWrite) := by
    intro tr' facts reason
    refine facts.pushPlain [] .closeWrite (by intro h; cases h) (by intro r h; cases h)
      (plainLocal tr' .closeWrite (Or.inr (Or.inl rfl))) ?_
    intro early limit _ old ev h
    cases h
    exact wireAllowed_close old (Or.inl reason)
  cases abort with
  | alert =>
    rename_i open_ _ _
    refine ⟨rfl, ?_⟩
    have open' := agree.openWire running open_
    have alertFacts := fatalFacts.pushPlain [] (.sendAlert ⟨2, a⟩) (by intro h; cases h)
      (by intro r h; cases h) (plainLocal _ _ (Or.inr (Or.inr ⟨_, rfl⟩))) (by
        intro early limit compat _ ev h
        cases h
        have base := agree.facts.wire early limit compat.of_snoc.of_snoc
        have allowed := wireAllowed_abortAlert base clean open' error
        simpa [push, Obs.steps, wireOfTrace, Obs.event, Tls.RuntimeEvent.wireEvent,
          Tls.runtimeWireEvents_snoc _ _ agree.facts.ordered, Tls.wireOf] using allowed)
    have alertWire := wireOfTrace_push fatalFacts [] (.sendAlert ⟨2, a⟩) (by intro h; cases h)
      (by intro r h; cases h)
    have closeFacts := closeAfter _ alertFacts ⟨(wireOfTrace cfg tr).length, by
        rw [alertWire]; simp only [List.length_append]; omega,
      by rw [alertWire, List.getElem?_append_left fatalLength]; exact fatalAt⟩
    exact Agree.erase c closeFacts
  | closed =>
    exact ⟨rfl, Agree.erase c fatalFacts⟩
  | held =>
    refine ⟨rfl, Agree.erase c (closeAfter _ fatalFacts ⟨_, fatalLength, fatalAt⟩)⟩
  | exhausted =>
    refine ⟨rfl, Agree.erase c (closeAfter _ fatalFacts ⟨_, fatalLength, fatalAt⟩)⟩

/-! ## The fields a committed message changes -/

section Fields

variable (w : Codec) (k : Crypto) (cfg : Config) (c : State) (s : Side) (m : Body) (phase : Phase)

local macro "field" f:term : tactic => `(tactic| (
  rw [commitMessage_proj $f (fun _ _ => rfl) (fun _ _ _ => rfl)]
  cases m <;>
    simp only [applyMessage, installEarly, installHandshake, installApplication, setTraffic,
      startResponse] <;>
    (repeat' split) <;> first | rfl | simp_all))

theorem commit_failed : (commitMessage w k cfg c s m phase).failed = c.failed := by field (State.failed)
theorem commit_nowMs : (commitMessage w k cfg c s m phase).nowMs = c.nowMs := by field (State.nowMs)
theorem bumpWrite_nowMs (kind : UInt8) : (bumpWrite cfg c kind).nowMs = c.nowMs := by
  unfold bumpWrite; split <;> rfl
theorem sentFlight_nowMs (planned sent : State) : (sentFlight c planned sent).nowMs = planned.nowMs := rfl
theorem bumpRead_nowMs : (bumpRead cfg c).nowMs = c.nowMs := by
  unfold bumpRead; split <;> rfl
theorem commit_readClosed : (commitMessage w k cfg c s m phase).readClosed = c.readClosed := by
  field (State.readClosed)
theorem commit_readCanceled :
    (commitMessage w k cfg c s m phase).readCanceled = c.readCanceled := by field (State.readCanceled)
theorem commit_writeClosed :
    (commitMessage w k cfg c s m phase).writeClosed = c.writeClosed := by field (State.writeClosed)
theorem commit_earlySent : (commitMessage w k cfg c s m phase).earlySent = c.earlySent := by field (State.earlySent)

theorem commit_firstHello : (commitMessage w k cfg c s m phase).firstHello =
    match m with | .clientHello ch => c.firstHello.or (some ch) | _ => c.firstHello := by field (State.firstHello)
theorem commit_hello : (commitMessage w k cfg c s m phase).hello =
    match m with | .clientHello ch => some ch | _ => c.hello := by field (State.hello)
theorem commit_earlyOffered : (commitMessage w k cfg c s m phase).earlyOffered =
    match m with | .clientHello ch => decide (Has ch.exts 42) | _ => c.earlyOffered := by field (State.earlyOffered)
theorem commit_ticketNonces : (commitMessage w k cfg c s m phase).ticketNonces =
    match m with
    | .newSessionTicket t =>
      if c.ticketNonces.length < cfg.ticketLimit then c.ticketNonces ++ [t.ticketNonce]
      else c.ticketNonces
    | _ => c.ticketNonces := by field (State.ticketNonces)
theorem commit_retry : (commitMessage w k cfg c s m phase).retry =
    match m with
    | .serverHello sh => if sh.random = w.retryRandom then some sh else c.retry
    | _ => c.retry := by field (State.retry)
theorem commit_serverFinished : (commitMessage w k cfg c s m phase).serverFinished =
    match m with
    | .finished _ => if c.phase = .connected then c.serverFinished
        else if s = .server then true else c.serverFinished
    | _ => c.serverFinished := by field (State.serverFinished)
theorem commit_clientFinished : (commitMessage w k cfg c s m phase).clientFinished =
    match m with
    | .finished _ => if c.phase = .connected then c.clientFinished
        else if s = .server then c.clientFinished else true
    | _ => c.clientFinished := by field (State.clientFinished)
theorem commit_earlyAccepted : (commitMessage w k cfg c s m phase).earlyAccepted =
    match m with
    | .serverHello sh => if sh.random = w.retryRandom then false else c.earlyAccepted
    | .encryptedExtensions es => decide (Has es 42)
    | _ => c.earlyAccepted := by field (State.earlyAccepted)
theorem commit_initialRequest : (commitMessage w k cfg c s m phase).initialRequest =
    match m with
    | .certificateRequest cr => if c.phase = .connected then c.initialRequest else some cr
    | _ => c.initialRequest := by field (State.initialRequest)
theorem commit_earlyEnded : (commitMessage w k cfg c s m phase).earlyEnded =
    match m with | .endOfEarlyData => true | _ => c.earlyEnded := by field (State.earlyEnded)
theorem commit_updatePending : (commitMessage w k cfg c s m phase).updatePending =
    match m with
    | .keyUpdate r => if s = cfg.side then (if r = 0 then false else c.updatePending)
        else (c.updatePending || r == 1)
    | _ => c.updatePending := by field (State.updatePending)

end Fields

/-! ## Who sends each message, and from which phase -/

section Phases

variable {w : Codec} {c : State} {s : Side} {p : Phase}

local macro "phase_cases" order:ident : tactic => `(tactic| (
  cases s <;> cases hp : c.phase <;> simp only [nextPhase, hp] at $order:ident <;>
    (try split_ifs at $order:ident) <;> simp_all))

theorem nextPhase_clientHello {ch : ClientHello} (order : nextPhase w c s (.clientHello ch) = some p) :
    s = .client ∧ (c.phase = .start ∨ c.phase = .retryHello) ∧ p = .answerHello := by
  phase_cases order

theorem nextPhase_serverHello {sh : ServerHello} (order : nextPhase w c s (.serverHello sh) = some p) :
    s = .server ∧ c.phase = .answerHello ∧ (p = .retryHello ∨ p = .encryptedExtensions) := by
  phase_cases order

theorem nextPhase_encryptedExtensions {es : List Extension}
    (order : nextPhase w c s (.encryptedExtensions es) = some p) :
    s = .server ∧ c.phase = .encryptedExtensions ∧ p = .serverAuth := by
  phase_cases order

theorem nextPhase_certificateRequest {cr : CertificateRequest}
    (order : nextPhase w c s (.certificateRequest cr) = some p) :
    s = .server ∧ ((c.phase = .serverAuth ∧ p = .serverCertificate) ∨
      (c.phase = .connected ∧ p = .connected)) := by
  phase_cases order

theorem nextPhase_finished {v : Bytes} (order : nextPhase w c s (.finished v) = some p) :
    (s = .server ∧ (c.phase = .serverAuth ∨ c.phase = .serverFinished) ∧ p = .clientStart) ∨
    (s = .client ∧ (((c.phase = .clientStart ∨ c.phase = .clientFinished) ∧ p = .connected) ∨
      (c.phase = .connected ∧ p = .connected))) := by
  phase_cases order

theorem nextPhase_endOfEarlyData (order : nextPhase w c s .endOfEarlyData = some p) :
    s = .client ∧ c.phase = .clientStart ∧ (p = .clientCertificate ∨ p = .clientFinished) := by
  phase_cases order

theorem nextPhase_newSessionTicket {t : NewSessionTicket}
    (order : nextPhase w c s (.newSessionTicket t) = some p) :
    s = .server ∧ p = c.phase ∧
      (c.clientFinished = true ∨ (c.serverFinished = true ∧ c.initialRequest = none)) := by
  phase_cases order

theorem nextPhase_keyUpdate {r : UInt8} (order : nextPhase w c s (.keyUpdate r) = some p) :
    p = c.phase ∧ (s = .server → c.serverFinished = true) ∧
      (s = .client → c.clientFinished = true ∧ c.response = none) := by
  phase_cases order

theorem nextPhase_certificate {cert : Certificate}
    (order : nextPhase w c s (.certificate cert) = some p) :
    (s = .server ∧ (c.phase = .serverAuth ∨ c.phase = .serverCertificate) ∧ p = .serverVerify) ∨
    (s = .client ∧ (c.phase = .clientStart ∨ c.phase = .clientCertificate) ∧
      (p = .clientFinished ∨ p = .clientVerify)) ∨
    (s = .client ∧ c.phase = .connected ∧ p = .connected) := by
  phase_cases order

theorem nextPhase_certificateVerify {cv : CertificateVerify}
    (order : nextPhase w c s (.certificateVerify cv) = some p) :
    (s = .server ∧ c.phase = .serverVerify ∧ p = .serverFinished) ∨
    (s = .client ∧ c.phase = .clientVerify ∧ p = .clientFinished) ∨
    (s = .client ∧ c.phase = .connected ∧ p = .connected) := by
  phase_cases order

end Phases

/-! ## Committing one handshake message -/

theorem has_iff (es : List Extension) (t : UInt16) : Has es t ↔ Tls.HasExt es t := by
  unfold Has findExt Tls.HasExt
  rw [Option.isSome_map, List.find?_isSome]
  simp

theorem helloChecks_decode {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side}
    {ch : ClientHello} (checked : Good (handshakeChecks w k cfg c s (.clientHello ch))) :
    ∀ e ∈ ch.exts, interpreted e.etype = true → (w.extension .ch e.etype e.data).isSome :=
  checked ((∀ e ∈ ch.exts, interpreted e.etype = true → (w.extension .ch e.etype e.data).isSome), 50)
    (by simp [handshakeChecks, messageChecks, helloChecks, extChecks])

theorem SentHello.earlyOffer {w : Codec} {k : Crypto} {cfg : Config} {now : Nat} {c : State}
    {ch : ClientHello} (sent : SentHello w k cfg now c ch) : EarlyOffer w k cfg ch := by
  obtain ⟨_, _, _, _, suites, _, _, _, _, _, _, _, psksOk, _, _, _, _, early⟩ := sent
  refine ⟨suites, fun has => ?_, fun o eo i identity hi => ?_⟩
  · obtain ⟨o, p, ext, first, byId, positive, member, hash, _⟩ := early has
    exact ⟨o, p, ext, first, byId, positive, member, hash⟩
  · obtain ⟨p, byId, _, ticketHash, _⟩ := psksOk o eo i identity hi
    exact ⟨p, byId, ticketHash⟩

theorem messageEvent_fromServer (s : Side) (m : Body) :
    (messageEvent s m).fromServer = decide (s = .server) := rfl

theorem local_iff (cfg : Config) (s : Side) :
    ((messageEvent s m).fromServer == fromServerOf cfg) = decide (s = cfg.side) := by
  unfold messageEvent fromServerOf
  cases s <;> cases cfg.side <;> rfl

/-- The wire event of a committed message is never application data. -/
theorem handshake_wire_quiet (fs : Bool) (e : Tls.HandshakeEvent) :
    ∀ ev ∈ ((Tls.RuntimeEvent.handshake e).wireEvent fs).toList, ∀ n, ev ≠ .sendApplicationData n := by
  intro ev mem n h
  subst h
  simp only [Tls.RuntimeEvent.wireEvent] at mem
  split at mem
  · simp at mem
  · split at mem <;> (try split at mem) <;> simp at mem

theorem has_true {es : List Extension} {t : UInt16} (h : decide (Has es t) = true) : Has es t := by
  simpa using h

theorem historyClientHellos_event (s : Side) (m : Body) :
    Tls.historyClientHellos [messageEvent s m] =
      match m with | .clientHello ch => if s = .server then [] else [ch] | _ => [] := by
  cases m <;> cases s <;> rfl

theorem historyServerHellos_event (s : Side) (m : Body) :
    Tls.historyServerHellos [messageEvent s m] =
      match m with | .serverHello sh => if s = .server then [sh] else [] | _ => [] := by
  cases m <;> cases s <;> rfl

theorem historyRequests_event (s : Side) (m : Body) :
    Tls.historyRequests [messageEvent s m] =
      match m with | .certificateRequest cr => if s = .server then [cr] else [] | _ => [] := by
  cases m <;> cases s <;> rfl

theorem mainComplete_append {h : List Tls.HandshakeEvent} (h' : List Tls.HandshakeEvent)
    (complete : Tls.MainComplete h) : Tls.MainComplete (h ++ h') := by
  obtain ⟨e, mem, rest⟩ := complete
  exact ⟨e, List.mem_append_left _ mem, rest⟩

theorem wire_handshake_local {cfg : Config} {s : Side} (m : Body) (mine : s = cfg.side) :
    (Tls.RuntimeEvent.handshake (messageEvent s m)).wireEvent (fromServerOf cfg) =
      some (.sendHandshake m.msgType (match m with | .keyUpdate r => some r | _ => none)) := by
  subst mine
  unfold Tls.RuntimeEvent.wireEvent messageEvent fromServerOf
  cases m <;> simp

theorem wire_handshake_peer {cfg : Config} {s : Side} {m : Body} (other : s ≠ cfg.side)
    {ev : Tls.Ev} (h : (Tls.RuntimeEvent.handshake (messageEvent s m)).wireEvent
      (fromServerOf cfg) = some ev) :
    ¬ ev.IsSend ∧ ev ≠ .closeWrite ∧ (∀ r, ev ≠ .deliver r) ∧
      (∀ n, ev ≠ .sendApplicationData n) ∧ (∀ t r, ev ≠ .sendHandshake t r) := by
  cases s <;> cases hs : cfg.side <;> simp [hs] at other <;>
    cases m <;> simp [Tls.RuntimeEvent.wireEvent, messageEvent, fromServerOf, hs] at h <;>
    (try split at h) <;> (cases h) <;> simp [Tls.Ev.IsSend]

section Commit

variable {w : Codec} {k : Crypto} {cfg : Config} {c : State}
  {tr tr' : List Tls.RuntimeStep} {s : Side} {m : Body} {phase : Phase}

/-- The ClientHello a message carries, if it is one. -/
def bodyHello : Body → Option ClientHello
  | .clientHello ch => some ch
  | _ => none

theorem commit_headHello (order : nextPhase w c s m = some phase)
    (histEq : hist tr' = hist tr ++ [messageEvent s m]) :
    Tls.headHello tr' = (Tls.headHello tr).or (bodyHello m) := by
  have single := historyClientHellos_event s m
  unfold Tls.headHello
  change (Tls.historyClientHellos (hist tr')).head? = _
  rw [histEq]
  unfold Tls.historyClientHellos at *
  rw [List.filterMap_append, List.head?_append, single]
  cases m with
  | clientHello ch => rw [(nextPhase_clientHello order).1]; rfl
  | _ => simp [bodyHello]

theorem commit_lastHello (order : nextPhase w c s m = some phase)
    (histEq : hist tr' = hist tr ++ [messageEvent s m]) :
    (Tls.historyClientHellos (hist tr')).getLast? =
      (bodyHello m).or (Tls.historyClientHellos (hist tr)).getLast? := by
  have single := historyClientHellos_event s m
  rw [histEq]
  unfold Tls.historyClientHellos at *
  rw [List.filterMap_append, List.getLast?_append, single]
  cases m with
  | clientHello ch => rw [(nextPhase_clientHello order).1]; rfl
  | _ => simp [bodyHello]

theorem wire_keyUpdate (cfg : Config) (s : Side) (r : UInt8) :
    (Tls.RuntimeEvent.handshake (messageEvent s (.keyUpdate r))).wireEvent (fromServerOf cfg) =
      some (if s = cfg.side then .sendHandshake 24 (some r) else .recvHandshake 24 (some r)) := by
  cases s <;> cases h : cfg.side <;>
    simp [Tls.RuntimeEvent.wireEvent, messageEvent, fromServerOf, h, Tls.Body.msgType,
      Tls.HsType.keyUpdate]

theorem wire_recvKU {cfg : Config} {s : Side} {m : Body}
    (h : (Tls.RuntimeEvent.handshake (messageEvent s m)).wireEvent (fromServerOf cfg) =
      some (.recvHandshake 24 (some 1))) : m = .keyUpdate 1 ∧ ¬ s = cfg.side := by
  cases m <;> cases s <;> cases hs : cfg.side <;>
    simp [Tls.RuntimeEvent.wireEvent, messageEvent, fromServerOf, hs, Tls.Body.msgType,
      Tls.HsType.keyUpdate, Tls.HsType.clientHello, Tls.HsType.serverHello,
      Tls.HsType.endOfEarlyData, Tls.HsType.encryptedExtensions, Tls.HsType.certificate,
      Tls.HsType.certificateRequest, Tls.HsType.certificateVerify, Tls.HsType.finished,
      Tls.HsType.newSessionTicket] at h ⊢
  all_goals first | exact h | (split at h <;> simp at h)

local macro "msg" : tactic => `(tactic| (
  rcases m with ch | sh | _ | es | cr | cert | cv | v | t | r <;>
    simp only [commit_firstHello, commit_hello, commit_earlyOffered, commit_retry,
      commit_serverFinished, commit_clientFinished, commit_earlyAccepted, commit_initialRequest,
      commit_earlyEnded, commit_updatePending, commit_earlySent, commitMessage_phase,
      bodyHello, Option.or_none, Option.none_or] at *))

set_option maxHeartbeats 1000000 in
theorem Running.commit (run : Running w k cfg c tr)
    (order : nextPhase w c s m = some phase)
    (checked : Good (handshakeChecks w k cfg c s m))
    (sends : s = cfg.side → SenderChecks w k cfg c.nowMs c s m)
    (histEq : hist tr' = hist tr ++ [messageEvent s m])
    (wireEq : wireOfTrace cfg tr' = wireOfTrace cfg tr ++
      ((Tls.RuntimeEvent.handshake (messageEvent s m)).wireEvent (fromServerOf cfg)).toList) :
    Running w k cfg (commitMessage w k cfg c s m phase) tr' := by
  have head := commit_headHello order histEq
  have last := commit_lastHello order histEq
  have memHist : ∀ e, e ∈ hist tr → e ∈ hist tr' := fun e mem => by
    rw [histEq]; exact List.mem_append_left _ mem
  have newHist : messageEvent s m ∈ hist tr' := by rw [histEq]; simp
  have serverRise : c.serverFinished = true →
      (commitMessage w k cfg c s m phase).serverFinished = true := by
    intro h; rw [commit_serverFinished]; cases m <;> simp [h]
  have clientRise : c.clientFinished = true →
      (commitMessage w k cfg c s m phase).clientFinished = true := by
    intro h; rw [commit_clientFinished]; cases m <;> simp [h]
  have localRise : TlsEngine.localFinished cfg c = true →
      TlsEngine.localFinished cfg (commitMessage w k cfg c s m phase) = true := by
    unfold TlsEngine.localFinished
    split <;> intro h
    · exact serverRise h
    · exact clientRise h
  have quietWire := handshake_wire_quiet (fromServerOf cfg) (messageEvent s m)
  refine {
    firstHello := ?_, hello := ?_, sameHello := ?_, startPhase := ?_, retryPhase := ?_,
    noRetry := ?_, helloDecodes := ?_, firstOffer := ?_, earlyOffered := ?_,
    ownFinished := ?_, clientFinished := ?_, serverFinished := ?_, clientAfterServer := ?_,
    afterServer := ?_, helloPhase := ?_, connected := ?_, earlyAccepted := ?_, requests := ?_,
    earlyEnded := ?_, earlyBytes := ?_, earlyNone := ?_, keyUpdate := ?_, noFinished := ?_, retryOk := ?_,
    retriedHello := ?_, serverNonces := ?_, helloQuic := ?_ }
  case refine_1 =>
    rw [head, ← run.firstHello, commit_firstHello]
    cases m <;> simp [bodyHello]
  case refine_2 =>
    rw [last, ← run.hello, commit_hello]
    cases m <;> simp [bodyHello]
  case refine_3 =>
    rw [commit_retry, commit_hello, commit_firstHello]
    cases m with
    | clientHello ch =>
      intro none_
      dsimp only at none_ ⊢
      obtain ⟨_, phases, _⟩ := nextPhase_clientHello order
      rcases phases with start | retry
      · simp [run.startPhase start]
      · have := run.retryPhase retry; rw [none_] at this; cases this
    | serverHello sh =>
      intro h
      dsimp only at h ⊢
      by_cases hr : sh.random = w.retryRandom
      · simp [hr] at h
      · simp only [hr, ite_false] at h
        exact run.sameHello h
    | _ => exact run.sameHello
  case refine_4 =>
    rw [commitMessage_phase, commit_firstHello]
    intro start
    subst start
    cases m with
    | newSessionTicket t => exact run.startPhase (nextPhase_newSessionTicket order).2.1.symm
    | keyUpdate r => exact run.startPhase (nextPhase_keyUpdate order).1.symm
    | _ => simp only [nextPhase] at order; (repeat' split at order) <;> simp_all
  case refine_5 =>
    rw [commitMessage_phase, commit_retry]
    intro retry
    subst retry
    cases m with
    | serverHello sh =>
      by_cases hr : sh.random = w.retryRandom
      · simp [hr]
      · simp only [hr, ite_false]
        apply run.retryPhase
        simp only [nextPhase] at order
        (repeat' split at order) <;> simp_all
    | _ =>
      apply run.retryPhase
      simp only [nextPhase] at order
      (repeat' split at order) <;> simp_all
  case refine_6 =>
    rw [commit_retry, histEq]
    intro none_ sh memAll
    rcases List.mem_append.mp memAll with mem | mem
    · clear memAll
      cases m with
      | serverHello sh0 =>
        dsimp only at none_
        by_cases hr : sh0.random = w.retryRandom
        · simp [hr] at none_
        · simp only [hr, ite_false] at none_
          exact run.noRetry none_ sh mem
      | _ => exact run.noRetry none_ sh mem
    · clear memAll
      simp only [List.mem_singleton] at mem
      cases m <;> simp [messageEvent] at mem
      rename_i sh0
      obtain ⟨_, rfl⟩ := mem
      dsimp only at none_
      by_cases hr : sh.random = w.retryRandom
      · simp [hr] at none_
      · exact hr
  case refine_8 =>
    rw [commit_hello]
    cases m with
    | clientHello ch =>
      intro ch' h
      simp only [Option.some.injEq] at h
      subst h
      exact helloChecks_decode checked
    | _ => exact run.helloDecodes
  case refine_9 =>
    rw [commit_firstHello]
    cases m with
    | clientHello ch =>
      intro ch' h client
      cases hf : c.firstHello with
      | some first =>
        rw [hf] at h
        simp only [Option.some_or, Option.some.injEq] at h
        subst h
        exact run.firstOffer _ hf client
      | none =>
        rw [hf] at h
        simp only [Option.none_or, Option.some.injEq] at h
        subst h
        have side := (nextPhase_clientHello order).1
        exact SentHello.earlyOffer (sends (side.trans client.symm))
    | _ => exact run.firstOffer
  case refine_10 =>
    rw [commit_earlyOffered, commit_hello]
    cases m with
    | clientHello ch => intro h; exact ⟨ch, rfl, has_true h⟩
    | _ => exact run.earlyOffered
  case refine_11 =>
    intro own
    by_cases before : TlsEngine.localFinished cfg c = true
    · obtain ⟨v, mem⟩ := run.ownFinished before
      exact ⟨v, memHist _ mem⟩
    · cases m with
      | finished v =>
        refine ⟨v, ?_⟩
        rw [histEq]
        apply List.mem_append_right
        have order' := nextPhase_finished order
        unfold TlsEngine.localFinished at own before
        rw [commit_serverFinished, commit_clientFinished] at own
        by_cases conn : c.phase = .connected
        · simp only [conn, ite_true] at own; exact absurd own before
        · simp only [conn, ite_false] at own
          simp only [List.mem_singleton, messageEvent, fromServerOf]
          cases s <;> cases hside : cfg.side <;> simp_all
      | _ =>
        unfold TlsEngine.localFinished at own before
        rw [commit_serverFinished, commit_clientFinished] at own
        exact absurd own before
  case refine_12 =>
    intro own
    by_cases before : c.clientFinished = true
    · rw [histEq]; exact mainComplete_append _ (run.clientFinished before)
    · rw [commit_clientFinished] at own
      cases m with
      | finished v =>
        refine ⟨messageEvent s (.finished v), newHist, ?_, rfl⟩
        dsimp only at own
        by_cases conn : c.phase = .connected
        · simp only [conn, ite_true] at own; exact absurd own before
        · cases s with
          | client => rfl
          | server => simp [conn] at own; exact absurd own before
      | _ => exact absurd own before
  case refine_13 =>
    intro own
    by_cases before : c.serverFinished = true
    · obtain ⟨v, mem⟩ := run.serverFinished before
      exact ⟨v, memHist _ mem⟩
    · rw [commit_serverFinished] at own
      cases m with
      | finished v =>
        refine ⟨v, ?_⟩
        dsimp only at own
        by_cases conn : c.phase = .connected
        · simp only [conn, ite_true] at own; exact absurd own before
        · cases s with
          | server => exact newHist
          | client => simp [conn] at own; exact absurd own before
      | _ => exact absurd own before
  case refine_14 =>
    intro own
    by_cases before : c.clientFinished = true
    · exact serverRise (run.clientAfterServer before)
    · rw [commit_clientFinished] at own
      rw [commit_serverFinished]
      cases m with
      | finished v =>
        dsimp only at own ⊢
        by_cases conn : c.phase = .connected
        · simp only [conn, ite_true] at own; exact absurd own before
        · simp only [conn, ite_false]
          cases s with
          | server => simp
          | client =>
            rcases nextPhase_finished order with ⟨h, _⟩ | ⟨_, ⟨phases, _⟩ | ⟨phases, _⟩⟩
            · cases h
            · simp only [reduceCtorEq, ite_false]
              apply run.afterServer
              rcases phases with h | h <;> simp [AfterServer, h]
            · exact absurd phases conn
      | _ => exact absurd own before
  case refine_15 =>
    rw [commitMessage_phase, commit_serverFinished]
    intro after
    cases m with
    | finished v =>
      rcases nextPhase_finished order with ⟨rfl, phases, rfl⟩ | ⟨rfl, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
      · have : c.phase ≠ .connected := by rcases phases with h | h <;> simp [h]
        simp [this]
      · simp [AfterServer] at after
      · simp [AfterServer] at after
    | endOfEarlyData =>
      obtain ⟨_, start, _⟩ := nextPhase_endOfEarlyData order
      exact run.afterServer (Or.inl start)
    | certificate cert =>
      rcases nextPhase_certificate order with ⟨_, _, rfl⟩ | ⟨_, phases, _⟩ | ⟨_, _, rfl⟩
      · simp [AfterServer] at after
      · apply run.afterServer
        rcases phases with h | h <;> simp [AfterServer, h]
      · simp [AfterServer] at after
    | certificateVerify cv =>
      rcases nextPhase_certificateVerify order with ⟨_, _, rfl⟩ | ⟨_, phases, _⟩ | ⟨_, _, rfl⟩
      · simp [AfterServer] at after
      · exact run.afterServer (by simp [AfterServer, phases])
      · simp [AfterServer] at after
    | newSessionTicket t =>
      obtain ⟨_, rfl, _⟩ := nextPhase_newSessionTicket order
      exact run.afterServer after
    | keyUpdate r =>
      obtain ⟨rfl, _⟩ := nextPhase_keyUpdate order
      exact run.afterServer after
    | clientHello ch =>
      obtain ⟨_, _, rfl⟩ := nextPhase_clientHello order
      simp [AfterServer] at after
    | serverHello sh =>
      obtain ⟨_, _, phases⟩ := nextPhase_serverHello order
      rcases phases with rfl | rfl <;> simp [AfterServer] at after
    | encryptedExtensions es =>
      obtain ⟨_, _, rfl⟩ := nextPhase_encryptedExtensions order
      simp [AfterServer] at after
    | certificateRequest cr =>
      rcases (nextPhase_certificateRequest order).2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        simp [AfterServer] at after
  case refine_16 =>
    rw [commitMessage_phase, commit_hello]
    intro notStart
    cases m with
    | clientHello ch => rfl
    | _ =>
      apply run.helloPhase
      intro start
      apply notStart
      simp only [nextPhase, start] at order
      (repeat' split at order) <;> simp_all
  case refine_17 =>
    rw [commitMessage_phase, commit_clientFinished]
    intro conn
    subst conn
    cases m with
    | finished v =>
      rcases nextPhase_finished order with ⟨_, _, h⟩ | ⟨rfl, ⟨phases, _⟩ | ⟨phases, _⟩⟩
      · cases h
      · have : c.phase ≠ .connected := by rcases phases with h | h <;> simp [h]
        simp [this]
      · simp [phases, run.connected phases]
    | clientHello ch => obtain ⟨_, _, h⟩ := nextPhase_clientHello order; cases h
    | serverHello sh =>
      obtain ⟨_, _, h⟩ := nextPhase_serverHello order; rcases h with h | h <;> cases h
    | encryptedExtensions es => obtain ⟨_, _, h⟩ := nextPhase_encryptedExtensions order; cases h
    | endOfEarlyData =>
      obtain ⟨_, _, h⟩ := nextPhase_endOfEarlyData order; rcases h with h | h <;> cases h
    | certificateRequest cr =>
      rcases (nextPhase_certificateRequest order).2 with ⟨_, h⟩ | ⟨conn, _⟩
      · cases h
      · exact run.connected conn
    | certificate cert =>
      rcases nextPhase_certificate order with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, conn, _⟩
      · cases h
      · rcases h with h | h <;> cases h
      · exact run.connected conn
    | certificateVerify cv =>
      rcases nextPhase_certificateVerify order with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, conn, _⟩
      · cases h
      · cases h
      · exact run.connected conn
    | newSessionTicket t =>
      exact run.connected (nextPhase_newSessionTicket order).2.1.symm
    | keyUpdate r => exact run.connected (nextPhase_keyUpdate order).1.symm
  case refine_18 =>
    rw [commit_earlyAccepted]
    intro server accepted
    cases m with
    | encryptedExtensions es =>
      dsimp only at accepted
      refine ⟨es, ?_, (has_iff es 42).mp (has_true accepted)⟩
      obtain ⟨side, _⟩ := nextPhase_encryptedExtensions order
      subst side
      exact newHist
    | serverHello sh =>
      by_cases hr : sh.random = w.retryRandom
      · simp [hr] at accepted
      · simp only [hr, ite_false] at accepted
        obtain ⟨ee, mem, has⟩ := run.earlyAccepted server accepted
        exact ⟨ee, memHist _ mem, has⟩
    | _ =>
      obtain ⟨ee, mem, has⟩ := run.earlyAccepted server accepted
      exact ⟨ee, memHist _ mem, has⟩
  case refine_19 =>
    rw [commit_clientFinished, commit_initialRequest, histEq]
    intro notFinished none_
    have split_ : Tls.historyRequests (hist tr ++ [messageEvent s m]) =
        Tls.historyRequests (hist tr) ++ Tls.historyRequests [messageEvent s m] :=
      List.filterMap_append
    rw [split_, historyRequests_event]
    cases m with
    | certificateRequest cr =>
      dsimp only at none_ notFinished
      by_cases conn : c.phase = .connected
      · have := run.connected conn
        simp [this] at notFinished
      · simp [conn] at none_
    | finished v =>
      dsimp only at none_ notFinished ⊢
      rw [List.append_nil]
      apply run.requests _ none_
      by_cases conn : c.phase = .connected
      · simpa [conn] using notFinished
      · cases s with
        | client => simp [conn] at notFinished
        | server => simpa [conn] using notFinished
    | _ => simpa using run.requests notFinished none_
  case refine_20 =>
    rw [commit_earlyEnded, histEq]
    intro notEnded mem
    cases m with
    | endOfEarlyData => cases notEnded
    | _ =>
      rcases List.mem_append.mp mem with mem | mem
      · exact run.earlyEnded notEnded mem
      · simp [messageEvent] at mem
  case refine_21 =>
    intro notFinished
    rw [commit_earlySent, wireEq, earlyAppDataBytes_append, earlyAppDataBytes_quiet _ quietWire]
    simp only [ite_self, Nat.add_zero]
    apply run.earlyBytes
    cases before : TlsEngine.localFinished cfg c
    · rfl
    · rw [localRise before] at notFinished; cases notFinished
  case refine_22 =>
    rw [commit_earlySent, commit_hello]
    intro h
    apply run.earlyNone
    rcases h with server | none_
    · exact Or.inl server
    · cases m <;> simp_all
  case refine_23 =>
    rw [commit_updatePending, wireEq]
    intro notPending i hi
    have old : c.updatePending = false → ∀ i,
        (wireOfTrace cfg tr)[i]? = some (.recvHandshake 24 (some 1)) →
        ∃ j, i < j ∧ j < (wireOfTrace cfg tr ++
          ((Tls.RuntimeEvent.handshake (messageEvent s m)).wireEvent (fromServerOf cfg)).toList).length ∧
        (wireOfTrace cfg tr ++
          ((Tls.RuntimeEvent.handshake (messageEvent s m)).wireEvent (fromServerOf cfg)).toList)[j]? =
          some (.sendHandshake 24 (some 0)) := by
      intro pending i hi
      obtain ⟨j, ij, jl, hj⟩ := run.keyUpdate pending i hi
      exact ⟨j, ij, by simp; omega, by rw [List.getElem?_append_left jl]; exact hj⟩
    rcases Nat.lt_or_ge i (wireOfTrace cfg tr).length with lt | ge
    · rw [List.getElem?_append_left lt] at hi
      cases m with
      | keyUpdate r =>
        dsimp only at notPending
        by_cases mine : s = cfg.side
        · by_cases zero : r = 0
          · subst zero
            have wireNew : (Tls.RuntimeEvent.handshake (messageEvent s (.keyUpdate 0))).wireEvent
                (fromServerOf cfg) = some (.sendHandshake 24 (some 0)) := by
              rw [wire_keyUpdate]; simp [mine]
            refine ⟨(wireOfTrace cfg tr).length, lt, ?_, ?_⟩
            · simp [wireNew]
            · rw [List.getElem?_append_right (le_refl _), wireNew]
              simp
          · simp only [mine, zero, ite_true, ite_false] at notPending
            exact old notPending i hi
        · simp only [mine, ite_false, Bool.or_eq_false_iff] at notPending
          exact old notPending.1 i hi
      | _ => exact old notPending i hi
    · rw [List.getElem?_append_right ge] at hi
      have mem := List.mem_of_getElem? hi
      exfalso
      cases found : (Tls.RuntimeEvent.handshake (messageEvent s m)).wireEvent (fromServerOf cfg) with
      | none => rw [found] at mem; simp at mem
      | some ev =>
        rw [found] at mem
        simp only [Option.toList_some, List.mem_singleton] at mem
        subst mem
        obtain ⟨rfl, notMine⟩ := wire_recvKU found
        dsimp only at notPending
        simp only [notMine, ite_false] at notPending
        simp at notPending

  case refine_24 =>
    intro notFinished
    rw [wireEq]
    rintro ⟨r, mem⟩
    have before : TlsEngine.localFinished cfg c = false := by
      cases h : TlsEngine.localFinished cfg c
      · rfl
      · rw [localRise h] at notFinished; cases notFinished
    rcases List.mem_append.mp mem with mem | mem
    · exact run.noFinished before ⟨r, mem⟩
    · by_cases mine : s = cfg.side
      · rw [wire_handshake_local m mine] at mem
        simp only [Option.toList_some, List.mem_singleton, Tls.Ev.sendHandshake.injEq] at mem
        obtain ⟨isFinished, _⟩ := mem
        cases m with
        | finished v =>
          unfold TlsEngine.localFinished at notFinished before
          rw [commit_serverFinished, commit_clientFinished] at notFinished
          dsimp only at notFinished
          cases s with
          | server =>
            rw [← mine] at notFinished before
            rcases nextPhase_finished order with ⟨_, phases, _⟩ | ⟨h, _⟩
            · have conn : c.phase ≠ .connected := by rcases phases with h | h <;> simp [h]
              simp [conn] at notFinished
            · cases h
          | client =>
            rw [← mine] at notFinished before
            by_cases conn : c.phase = .connected
            · simp [run.connected conn] at before
            · simp [conn] at notFinished
        | _ => simp only [Tls.Body.msgType] at isFinished; exact absurd isFinished (by decide)
      · cases hw : (Tls.RuntimeEvent.handshake (messageEvent s m)).wireEvent (fromServerOf cfg) with
        | none => rw [hw] at mem; simp at mem
        | some ev =>
          rw [hw] at mem
          simp only [Option.toList_some, List.mem_singleton] at mem
          subst mem
          exact (wire_handshake_peer mine hw).2.2.2.2 20 r rfl
  case refine_7 =>
    intro hrr h
    rw [commit_retry] at h
    have servers : Tls.historyServerHellos (hist tr') =
        Tls.historyServerHellos (hist tr) ++ Tls.historyServerHellos [messageEvent s m] := by
      rw [histEq]; unfold Tls.historyServerHellos; rw [List.filterMap_append]
    rw [servers, List.find?_append, commit_firstHello, historyServerHellos_event]
    -- A HelloRetryRequest already saved, with no new one.
    have kept : c.retry = some hrr → ∀ (x : Option ServerHello) (y : Option ClientHello),
        (∀ f, c.firstHello = some f → y = some f) →
        ((Tls.historyServerHellos (hist tr)).find? (fun sh => sh.random == w.retryRandom)).or x =
          some hrr ∧ ∃ ch1, y = some ch1 ∧ RetryFacts w k ch1 hrr := by
      intro h x y hy
      obtain ⟨found, ch1, f, facts⟩ := run.retryOk hrr h
      exact ⟨by rw [found]; rfl, ch1, hy ch1 f, facts⟩
    cases m with
    | serverHello sh =>
      dsimp only at h ⊢
      by_cases hr : sh.random = w.retryRandom
      · simp only [hr, ite_true, Option.some.injEq] at h
        subst h
        have msgGood : Good (commonHelloChecks w k c sh ++ RetryChecks w k c sh) := by
          intro x mem
          apply checked x
          simp only [handshakeChecks, messageChecks, hr, ite_true]
          exact List.mem_append_right _ (List.mem_append_left _ mem)
        have tail : ∀ x, x ∈ [(c.retry = none, (10 : UInt8)),
            (RetryChanges sh (helloOf c), 47),
            ((∀ g, ExtIs w sh.exts 51 (.selectedGroup g) →
              grouped w (helloOf c) g ∧ ¬ offered w (helloOf c) g), 47),
            ((k.suite sh.cipherSuite).isSome, 47)] → x.1 :=
          fun x mem => msgGood x (List.mem_append_right _ (List.mem_append_right _ mem))
        have retryNone : c.retry = none := tail _ List.mem_cons_self
        have answer := (nextPhase_serverHello order).2.1
        obtain ⟨ch1, hello⟩ := Option.isSome_iff_exists.mp
          (run.helloPhase (by rw [answer]; exact fun h => by cases h))
        have first : c.firstHello = some ch1 := (run.sameHello retryNone).symm.trans hello
        have helloIs : helloOf c = ch1 := by simp [helloOf, hello]
        have none_ : (Tls.historyServerHellos (hist tr)).find?
            (fun sh => sh.random == w.retryRandom) = none := by
          rw [List.find?_eq_none]
          intro x mem
          have inHist : (⟨true, .serverHello x⟩ : Tls.HandshakeEvent) ∈ hist tr := by
            unfold Tls.historyServerHellos at mem
            obtain ⟨e, he, ex⟩ := List.mem_filterMap.mp mem
            obtain ⟨fs, body⟩ := e
            cases fs <;> cases body <;> simp at ex
            subst ex; exact he
          simpa using run.noRetry retryNone x inHist
        refine ⟨?_, ch1, first, hr, fun x mem => ?_, ?_, ?_, ?_, ?_, run.helloDecodes ch1 hello⟩
        · rw [(nextPhase_serverHello order).1]
          simp [none_, hr]
        · rw [← helloIs] at mem
          exact msgGood x (List.mem_append_right _ (List.mem_append_left _ mem))
        · rw [← helloIs]
          exact tail _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rw [← helloIs]
          exact tail _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        · rw [← helloIs]
          exact msgGood _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
        · exact tail _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))
      · simp only [hr, ite_false] at h
        exact kept h _ _ (fun _ f => f)
    | clientHello ch =>
      dsimp only at h ⊢
      exact kept h _ _ (fun f hf => by rw [hf]; rfl)
    | _ => exact kept h _ _ (fun f hf => hf)
  case refine_25 =>
    intro hrr ch1 ch2 hRetry hFirst hPhase hHello
    rw [commit_retry] at hRetry
    rw [commit_firstHello] at hFirst
    rw [commitMessage_phase] at hPhase
    rw [commit_hello] at hHello
    cases m with
    | clientHello ch =>
      dsimp only at hRetry hFirst hHello
      have e2 : ch = ch2 := Option.some.inj hHello
      subst e2
      obtain ⟨_, phases, _⟩ := nextPhase_clientHello order
      obtain ⟨_, ch0, f0, _⟩ := run.retryOk hrr hRetry
      rcases phases with start | retryP
      · rw [run.startPhase start] at f0
        cases f0
      · rw [f0] at hFirst
        have e1 : ch0 = ch1 := Option.some.inj hFirst
        subst e1
        exact (checked (RetryHello w k cfg ch0 hrr ch ∧ RetryOrder ch0 ch, 47) (by
          simp only [handshakeChecks, messageChecks, f0, hRetry]
          exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))).1
    | serverHello sh =>
      dsimp only at hRetry hFirst hHello
      obtain ⟨server, answer, _⟩ := nextPhase_serverHello order
      subst server
      by_cases hr : sh.random = w.retryRandom
      · simp only [nextPhase, answer, hr, ite_true, Option.some.injEq] at order
        exact absurd order.symm hPhase
      · simp only [hr, ite_false] at hRetry
        exact run.retriedHello hrr ch1 ch2 hRetry hFirst (by rw [answer]; exact fun h => by cases h)
          hHello
    | _ =>
      dsimp only at hRetry hFirst hHello
      refine run.retriedHello hrr ch1 ch2 hRetry hFirst (fun retryP => ?_) hHello
      simp only [nextPhase, retryP] at order
      (repeat' split at order) <;> simp_all
  case refine_26 =>
    intro server
    obtain ⟨eq, nd⟩ := run.serverNonces server
    rw [commit_ticketNonces, histEq]
    unfold ticketNoncesOf at eq ⊢
    rw [List.filterMap_append, eq]
    cases m with
    | newSessionTicket t =>
      have sServer := (nextPhase_newSessionTicket order).1
      subst sServer
      obtain ⟨_, fresh, under, _⟩ := sends server.symm
      simp only [messageEvent, decide_true, List.filterMap_cons, List.filterMap_nil, under,
        ite_true]
      refine ⟨trivial, List.nodup_append.mpr ⟨nd, List.nodup_singleton _, ?_⟩⟩
      intro a ha b hb same
      rw [List.mem_singleton] at hb
      exact fresh (hb ▸ same ▸ ha)
    | _ => simpa [messageEvent] using nd
  case refine_27 =>
    rw [commit_hello]
    cases m with
    | clientHello ch =>
      intro ch' h quic
      simp only [Option.some.injEq] at h
      subst h
      exact checked ((cfg.transport = .quic → Has ch.exts 57), 109)
        (by simp [handshakeChecks, messageChecks, quicChecks]) quic
    | _ => exact run.helloQuic

end Commit

/-! ## The events of one committed message -/

theorem take_snoc_length {α : Type} (tr : List α) (x : α) : (tr ++ [x]).take tr.length = tr :=
  List.take_left' rfl

theorem runtimeLocal_handshake {fs tc : Bool} {client : Tls.ClientPolicy}
    {tr : List Tls.RuntimeStep} {e : Tls.HandshakeEvent} {snap : List Bytes}
    (clean : ∀ y ∈ tr, ¬ y.event.Fails)
    (closure : e.fromServer ≠ fs → ∀ y ∈ tr, ∀ a, y.event = .receiveAlert a →
      ¬ Tls.Alert.IsClosure a.description)
    (eoed : e = ⟨false, .endOfEarlyData⟩ →
      ∃ v, (⟨true, .finished v⟩ : Tls.HandshakeEvent) ∈ Tls.runtimeHistory tr)
    (nst : ∀ t, e = ⟨true, .newSessionTicket t⟩ →
      (∃ v, (⟨true, .finished v⟩ : Tls.HandshakeEvent) ∈ Tls.runtimeHistory tr) ∧
      (Tls.MainComplete (Tls.runtimeHistory tr) ∨ Tls.historyRequests (Tls.runtimeHistory tr) = [])) :
    Tls.RuntimeLocal fs tc client (tr ++ [⟨.handshake e, snap⟩]) tr.length
      ⟨.handshake e, snap⟩ := by
  unfold Tls.RuntimeLocal
  simp only [take_snoc_length]
  refine ⟨fun h => absurd (fails_snoc_iff clean h) (by simp [Tls.RuntimeEvent.Fails]),
    fun h => (by cases h), fun _ h => (by cases h), ?_, fun h => (by cases h), fun _ h => (by cases h),
    fun h => (by cases h), fun _ _ h => (by cases h), ?_, ?_, ?_⟩
  · intro prior mem a ev isClosure e' h
    cases h
    by_contra other
    exact closure other prior mem a ev isClosure
  · intro h; cases h; exact eoed rfl
  · intro _ h; cases h; exact eoed rfl
  · intro t h; cases h; exact nst t rfl

/-- A handshake message this endpoint sends, on a clean and open history. -/
theorem wireAllowed_sendHandshake {e : Bool} {l : Option UInt32} {ws : List Tls.Ev}
    {t : UInt8} {r : Option UInt8}
    (old : Tls.TraceOk e l ws) (clean : CleanWire ws) (open_ : OpenWire ws)
    (keyUpdate : t = 24 → ∃ i, i < ws.length ∧ ws[i]? = some (.sendHandshake 20 none))
    (request : ∀ v, r = some v → t = 24 ∧ (v = 0 ∨ v = 1))
    (notNone : t = 24 → r ≠ none) :
    Tls.WireAllowed e l ws (.sendHandshake t r) := by
  refine ⟨fun i a h err => absurd err (clean.1 i a h), fun i a h err => absurd err (clean.2.1 i a h),
    fun i a h close => absurd close (open_ i a h), fun h => (by cases h),
    fun i h => absurd h (clean.2.2 i), fun r h => (by cases h), fun a h => (by cases h),
    fun n h => (by cases h), limit_quiet old (by intro n h; cases h), ?_, fun n h => (by cases h),
    ?_, ?_⟩
  · intro r' h
    cases h
    exact keyUpdate rfl
  · intro t' v h
    cases h
    exact request v rfl
  · intro h
    cases h
    exact notNone rfl rfl

theorem serverName_hostName {w : Codec} (ext : CodecExtensions w) (ch : ClientHello)
    (decodes : ∀ e ∈ ch.exts, interpreted e.etype = true →
      (w.extension .ch e.etype e.data).isSome) :
    ch.ServerName (hostName w ch) := by
  unfold hostName
  cases hf : findExt ch.exts 0 with
  | none =>
    left
    refine ⟨rfl, Or.inl ?_⟩
    rintro ⟨e, mem, isName⟩
    have : (ch.exts.find? fun e' => e'.etype == 0).isSome := by
      rw [List.find?_isSome]; exact ⟨e, mem, by simp [isName, Tls.ExtType.serverName]⟩
    unfold findExt at hf
    rw [Option.map_eq_none_iff] at hf
    rw [hf] at this
    cases this
  | some bytes =>
    obtain ⟨e, found, rfl⟩ := Option.map_eq_some_iff.mp hf
    have ⟨mem, isZero⟩ : e ∈ ch.exts ∧ e.etype = 0 := by
      have := List.find?_some found
      exact ⟨List.mem_of_find?_eq_some found, by simpa using this⟩
    have some_ := decodes e mem (by rw [isZero]; rfl)
    rw [isZero] at some_
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp some_
    have parses := ext.sound .ch 0 e.data v rfl hv
    simp only [Option.bind_some, hv]
    cases v <;> simp [ExtValue.Parses] at parses
    case names ns =>
      have extIs : Tls.ExtIs ch.exts Tls.ExtType.serverName Tls.serverNameListG ns :=
        ⟨e.data, hf, parses⟩
      cases hn : ns.find? fun n => n.nameType == 0 with
      | none =>
        left
        refine ⟨by simp [hn], Or.inr ⟨ns, extIs, ?_⟩⟩
        intro n mem' hostType
        have := List.find?_eq_none.mp hn n mem'
        simp [hostType, Tls.hostNameType] at this
      | some n =>
        right
        exact ⟨ns, n, extIs, List.mem_of_find?_eq_some hn,
          by simpa [Tls.hostNameType] using List.find?_some hn, by simp [hn]⟩

/-! ## Pushing API events and handshake messages -/

/-- Observations that are API events only: they change neither the
handshake history nor the wire history. -/
def Obs.Quiet : Obs → Prop
  | .peerGroups | .serverName _ | .endOfData | .cacheTicket _ _ => True
  | _ => False

theorem Obs.Quiet.notData {o : Obs} (q : o.Quiet) : o ≠ .receiveData := by
  intro h; subst h; exact q

theorem Obs.Quiet.wire {o : Obs} (q : o.Quiet) (fs : Bool) : o.event.wireEvent fs = none := by
  cases o <;> first | (simp [Obs.Quiet] at q; done) | rfl

theorem Obs.Quiet.hist {o : Obs} (q : o.Quiet) (s : List Bytes) (tr : List Tls.RuntimeStep) :
    hist (push s tr o) = hist tr := by
  rw [hist_push s tr o q.notData]
  cases o <;> first | (simp [Obs.Quiet] at q; done) | simp

/-- An API event keeps the invariant at the same state. -/
theorem Agree.pushQuiet {w : Codec} {k : Crypto} {cfg : Config} {d : State}
    {tr : List Tls.RuntimeStep} (agree : Agree w k cfg d tr)
    (s : List Bytes) (o : Obs) (quiet : o.Quiet)
    (local_ : ∀ tc client, Tls.RuntimeLocal (fromServerOf cfg) tc client
      (tr ++ [⟨o.event, s⟩]) tr.length ⟨o.event, s⟩) :
    Agree w k cfg d (push s tr o) := by
  have notData := quiet.notData
  have notDeliver : ∀ r, o.event ≠ .deliverApplicationData r := by
    intro r h; cases o <;> first | (simp [Obs.Quiet] at quiet; done) | cases h
  have facts := agree.facts.pushPlain s o notData notDeliver local_ (by
    intro _ _ _ _ ev h; rw [quiet.wire] at h; cases h)
  have wireSame : wireOfTrace cfg (push s tr o) = wireOfTrace cfg tr ++ [] := by
    rw [wireOfTrace_push agree.facts s o notData notDeliver, quiet.wire]; rfl
  have members : ∀ x ∈ push s tr o, x ∈ tr ∨ x.event = o.event := by
    intro x mem
    rw [push_single s tr o notData] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact Or.inl mem
    · simp at mem; exact Or.inr (by rw [mem])
  refine ⟨facts, agree.erased, ?_, ?_, ?_, fun r => ?_⟩
  · intro x mem f
    rcases members x mem with mem | ev
    · exact agree.fails x mem f
    · rw [ev] at f; cases o <;> first | (simp [Obs.Quiet] at quiet; done) | exact absurd f id
  · intro x mem a ev close
    rcases members x mem with mem | ev'
    · exact agree.closeNotify x mem a ev close
    · rw [ev'] at ev; cases o <;> first | (simp [Obs.Quiet] at quiet; done) | cases ev
  · intro x mem a ev close
    rcases members x mem with mem | ev'
    · exact agree.closure x mem a ev close
    · rw [ev'] at ev; cases o <;> first | (simp [Obs.Quiet] at quiet; done) | cases ev
  · exact (agree.running r).extend (quiet.hist s tr) [] wireSame (by simp)

theorem runtimeLocal_quiet {fs tc : Bool} {client : Tls.ClientPolicy}
    {tr : List Tls.RuntimeStep} {o : Obs} {snap : List Bytes} (quiet : o.Quiet)
    (clean : ∀ y ∈ tr, ¬ y.event.Fails)
    (groups : o = .peerGroups → Tls.MainComplete (Tls.runtimeHistory tr))
    (named : ∀ n, o = .serverName n →
      (∃ sh ∈ Tls.historyServerHellos (Tls.runtimeHistory tr), ¬ sh.IsRetry ∧
        Tls.HasExt sh.exts Tls.ExtType.preSharedKey) →
      ∃ ch, (Tls.historyClientHellos (Tls.runtimeHistory tr)).getLast? = some ch ∧
        ch.ServerName n)
    (endOfData : o = .endOfData → ∃ prior ∈ tr, ∃ a, prior.event = .receiveAlert a ∧
      a.description = Tls.Alert.closeNotify)
    (cache : ∀ t age, o = .cacheTicket t age → age ≤ 604800 * 1000) :
    Tls.RuntimeLocal fs tc client (tr ++ [⟨o.event, snap⟩]) tr.length ⟨o.event, snap⟩ := by
  unfold Tls.RuntimeLocal
  simp only [take_snoc_length]
  have notFail : ¬ o.event.Fails := by
    cases o <;> simp [Obs.Quiet] at quiet <;> simp [Obs.event, Tls.RuntimeEvent.Fails]
  cases o <;> simp only [Obs.Quiet] at quiet
  all_goals
    refine ⟨fun h => absurd (fails_snoc_iff clean h) notFail, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intros
  all_goals simp_all [Obs.event]

/-! ## The invariant across one committed message -/

theorem mem_wire_of_mem {cfg : Config} {tr : List Tls.RuntimeStep} {x : Tls.RuntimeStep}
    {ev : Tls.Ev} (mem : x ∈ tr) (notDeliver : ∀ r, x.event ≠ .deliverApplicationData r)
    (h : x.event.wireEvent (fromServerOf cfg) = some ev) :
    ∃ i, i < (wireOfTrace cfg tr).length ∧ (wireOfTrace cfg tr)[i]? = some ev := by
  have member : ev ∈ wireOfTrace cfg tr := by
    unfold wireOfTrace Tls.runtimeWireEvents
    refine List.mem_filterMap.mpr ⟨x, mem, ?_⟩
    split
    · rename_i r e; exact absurd e (notDeliver r)
    · exact h
  obtain ⟨i, hi⟩ := List.getElem?_of_mem member
  exact ⟨i, (List.getElem?_eq_some_iff.mp hi).1, hi⟩

theorem finished_in_wire {cfg : Config} {tr : List Tls.RuntimeStep} {v : Bytes}
    (mem : (⟨fromServerOf cfg, .finished v⟩ : Tls.HandshakeEvent) ∈ hist tr) :
    ∃ i, i < (wireOfTrace cfg tr).length ∧
      (wireOfTrace cfg tr)[i]? = some (.sendHandshake 20 none) := by
  unfold hist Tls.runtimeHistory at mem
  obtain ⟨x, xmem, hx⟩ := List.mem_filterMap.mp mem
  have ev : x.event = .handshake ⟨fromServerOf cfg, .finished v⟩ := by
    revert hx; cases x.event <;> simp
  apply mem_wire_of_mem xmem (by intro r h; rw [ev] at h; cases h)
  rw [ev]
  simp [Tls.RuntimeEvent.wireEvent, Tls.Body.msgType, Tls.HsType.finished]

theorem Agree.commit {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {tr : List Tls.RuntimeStep} {s : Side} {m : Body} {phase : Phase}
    (agree : Agree w k cfg c tr) (running : c.failed = false) (ext : CodecExtensions w)
    (order : nextPhase w c s m = some phase)
    (checked : Good (handshakeChecks w k cfg c s m))
    (sends : s = cfg.side → SenderChecks w k cfg c.nowMs c s m ∧ c.writeClosed = false)
    (reads : s ≠ cfg.side → c.readClosed = false ∧ c.readCanceled = false)
    (snap : List Bytes) :
    Agree w k cfg (commitMessage w k cfg c s m phase)
      (pushAll snap tr (committedObs w cfg c s m)) := by
  have run := agree.running running
  have clean := agree.cleanWire running
  have noFail := no_fails_of_running agree running
  have notData : Obs.handshake (messageEvent s m) ≠ .receiveData := by intro h; cases h
  have notDeliver : ∀ r, (Obs.handshake (messageEvent s m)).event ≠ .deliverApplicationData r := by
    intro r h; cases h
  have closureOk : (messageEvent s m).fromServer ≠ fromServerOf cfg → ∀ y ∈ tr, ∀ a,
      y.event = .receiveAlert a → ¬ Tls.Alert.IsClosure a.description := by
    intro ne y mem a ev close
    have notMine : s ≠ cfg.side := by
      intro same; subst same; exact ne rfl
    obtain ⟨rc, rcn⟩ := reads notMine
    rcases agree.closure y mem a ev close with h | h <;> simp_all
  have eoedOk : messageEvent s m = ⟨false, .endOfEarlyData⟩ →
      ∃ v, (⟨true, .finished v⟩ : Tls.HandshakeEvent) ∈ Tls.runtimeHistory tr := by
    intro h
    cases m <;> simp [messageEvent] at h
    obtain ⟨_, start, _⟩ := nextPhase_endOfEarlyData order
    exact run.serverFinished (run.afterServer (Or.inl start))
  have nstOk : ∀ t, messageEvent s m = ⟨true, .newSessionTicket t⟩ →
      (∃ v, (⟨true, .finished v⟩ : Tls.HandshakeEvent) ∈ Tls.runtimeHistory tr) ∧
      (Tls.MainComplete (Tls.runtimeHistory tr) ∨
        Tls.historyRequests (Tls.runtimeHistory tr) = []) := by
    intro t h
    cases m <;> simp [messageEvent] at h
    obtain ⟨_, _, cond⟩ := nextPhase_newSessionTicket order
    rcases cond with cf | ⟨sf, ir⟩
    · exact ⟨run.serverFinished (run.clientAfterServer cf), Or.inl (run.clientFinished cf)⟩
    · refine ⟨run.serverFinished sf, ?_⟩
      cases hc : c.clientFinished
      · exact Or.inr (run.requests hc ir)
      · exact Or.inl (run.clientFinished hc)
  have wireOk : ∀ early limit, Tls.Compat early limit (fixedBy w cfg)
      (tr ++ [⟨(Obs.handshake (messageEvent s m)).event, snap⟩]) →
      Tls.TraceOk early limit (Tls.runtimeWireEvents (fromServerOf cfg) tr) →
      ∀ ev, (Obs.handshake (messageEvent s m)).event.wireEvent (fromServerOf cfg) = some ev →
        Tls.WireAllowed early limit (Tls.runtimeWireEvents (fromServerOf cfg) tr) ev := by
    intro early limit _ old ev h
    by_cases mine : s = cfg.side
    · rw [Obs.event, wire_handshake_local m mine] at h
      cases h
      obtain ⟨_, open_⟩ := sends mine
      apply wireAllowed_sendHandshake old clean (agree.openWire running open_)
      · intro isKU
        cases m <;> simp only [Tls.Body.msgType] at isKU <;> try exact absurd isKU (by decide)

        obtain ⟨_, sf, cf⟩ := nextPhase_keyUpdate order
        have own : TlsEngine.localFinished cfg c = true := by
          unfold TlsEngine.localFinished
          cases s with
          | server => simp [← mine, sf rfl]
          | client => simp [← mine, (cf rfl).1]
        obtain ⟨v, mem⟩ := run.ownFinished own
        exact finished_in_wire mem
      · intro v hv
        cases m with
        | keyUpdate r =>
          simp only [Option.some.injEq] at hv
          subst hv
          exact ⟨rfl, checked (r = 0 ∨ r = 1, 47) (by simp [handshakeChecks, messageChecks])⟩
        | _ => simp at hv
      · intro isKU hn
        cases m <;> simp only [Tls.Body.msgType] at isKU hn <;>
          first | exact absurd isKU (by decide) | cases hn
    · obtain ⟨passive, notClose, notDel, quiet, notOwn⟩ := wire_handshake_peer mine h
      exact wireAllowed_passive old clean passive notClose notDel quiet notOwn
  have facts1 := agree.facts.pushPlain snap (.handshake (messageEvent s m)) notData notDeliver
    (fun _ _ => runtimeLocal_handshake noFail closureOk eoedOk nstOk) wireOk
  have hist1 := hist_push snap tr (.handshake (messageEvent s m)) notData
  have wire1 := wireOfTrace_push agree.facts snap (.handshake (messageEvent s m)) notData notDeliver
  have members1 : ∀ x ∈ push snap tr (.handshake (messageEvent s m)),
      x ∈ tr ∨ x.event = .handshake (messageEvent s m) := by
    intro x mem
    rw [push_single snap tr _ notData] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact Or.inl mem
    · simp at mem; exact Or.inr (by rw [mem]; rfl)
  have agree1 : Agree w k cfg (commitMessage w k cfg c s m phase)
      (push snap tr (.handshake (messageEvent s m))) := by
    refine ⟨facts1, ?_, ?_, ?_, ?_, ?_⟩
    · intro f; rw [commit_failed, running] at f; cases f
    · intro x mem f
      rcases members1 x mem with mem | ev
      · exact absurd f (noFail x mem)
      · rw [ev] at f; exact absurd f id
    · intro x mem a ev close
      rcases members1 x mem with mem | ev'
      · rw [commit_writeClosed]; exact agree.closeNotify x mem a ev close
      · rw [ev'] at ev; cases ev
    · intro x mem a ev close
      rcases members1 x mem with mem | ev'
      · rw [commit_readClosed, commit_readCanceled]; exact agree.closure x mem a ev close
      · rw [ev'] at ev; cases ev
    · intro _
      exact run.commit order checked (fun h => (sends h).1) (by simpa using hist1)
        (by simpa [Obs.event] using wire1)
  rw [committedObs, pushAll_cons]
  unfold messageObs
  cases m with
  | finished v =>
    dsimp only
    split
    · rename_i cond
      obtain ⟨client, conn⟩ := cond
      subst client
      have notStart : c.phase ≠ .start := by
        rcases nextPhase_finished order with ⟨h, _⟩ | ⟨_, ⟨phases, _⟩ | ⟨phases, _⟩⟩
        · cases h
        · rcases phases with h | h <;> simp [h]
        · exact absurd phases conn
      obtain ⟨ch, hc⟩ := Option.isSome_iff_exists.mp (run.helloPhase notStart)
      have helloIs : helloOf c = ch := by simp [helloOf, hc]
      have histSame : hist (push snap tr (.handshake (messageEvent .client (.finished v)))) =
          hist tr ++ [⟨false, .finished v⟩] := by rw [hist1]; rfl
      have lastSame : (Tls.historyClientHellos (hist tr ++ [⟨false, .finished v⟩])).getLast? =
          some ch := by
        have split_ : Tls.historyClientHellos (hist tr ++ [⟨false, .finished v⟩]) =
            Tls.historyClientHellos (hist tr) := by
          unfold Tls.historyClientHellos
          rw [List.filterMap_append]
          simp
        rw [split_, ← run.hello]
        exact hc
      have clean1 : ∀ y ∈ push snap tr (.handshake (messageEvent .client (.finished v))),
          ¬ y.event.Fails := by
        intro y mem
        rcases members1 y mem with mem | ev
        · exact noFail y mem
        · rw [ev]; exact id
      have nameLocal := fun tc client => runtimeLocal_quiet (fs := fromServerOf cfg) (tc := tc)
        (client := client) (snap := snap)
        (tr := push snap tr (.handshake (messageEvent .client (.finished v))))
        (o := .serverName (hostName w (helloOf c))) trivial clean1
        (by intro h; cases h)
        (by
          intro n h _
          cases h
          refine ⟨ch, ?_, ?_⟩
          · change (Tls.historyClientHellos (hist _)).getLast? = some ch
            rw [histSame]
            exact lastSame
          · rw [helloIs]; exact serverName_hostName ext ch (run.helloDecodes ch hc))
        (by intro h; cases h) (by intro _ _ h; cases h)
      have agree2 := agree1.pushQuiet snap (.serverName (hostName w (helloOf c))) trivial nameLocal
      split
      · simp only [List.singleton_append, pushAll_cons, pushAll_nil]
        refine agree2.pushQuiet snap .peerGroups trivial fun tc client =>
          runtimeLocal_quiet trivial ?_ (fun _ => ?_) (by intro _ h; cases h) (by intro h; cases h)
            (by intro _ _ h; cases h)
        · intro y mem
          rw [push_single _ _ _ (by intro h; cases h)] at mem
          rcases List.mem_append.mp mem with mem | mem
          · exact clean1 y mem
          · simp at mem; rw [mem]; exact id
        · change Tls.MainComplete (hist _)
          rw [Obs.Quiet.hist (o := .serverName (hostName w (helloOf c))) trivial, histSame]
          exact ⟨⟨false, .finished v⟩, by simp, rfl, rfl⟩
      · simpa [pushAll] using agree2
    · exact agree1
  | newSessionTicket t =>
    dsimp only
    split
    · simp only [pushAll_cons, pushAll_nil]
      refine agree1.pushQuiet snap (.cacheTicket t 0) trivial fun tc client =>
        runtimeLocal_quiet trivial ?_ (by intro h; cases h) (by intro _ h; cases h)
          (by intro h; cases h) (fun _ _ h => by cases h; simp)
      intro y mem
      rcases members1 y mem with mem | ev
      · exact noFail y mem
      · rw [ev]; exact id
    · exact agree1
  | _ => exact agree1



/-! ## Receiving a record -/

theorem sameView_refl (c : State) : SameView c c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Fields outside the view may change freely. -/
theorem Agree.otherFields {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {tr : List Tls.RuntimeStep} (agree : Agree w k cfg c tr) (v : SameView c d)
    (running : c.failed = false) : Agree w k cfg d tr :=
  agree.sameView v (fun f => by rw [v.failed, running] at f; cases f)

theorem members_snoc {tr : List Tls.RuntimeStep} {x y : Tls.RuntimeStep}
    (mem : y ∈ tr ++ [x]) : y ∈ tr ∨ y = x := by
  rcases List.mem_append.mp mem with mem | mem
  · exact Or.inl mem
  · simp at mem; exact Or.inr mem


theorem length_filterMap_congr {α β γ : Type} {f : α → Option β} {g : α → Option γ} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).isSome = (g a).isSome) →
      (l.filterMap f).length = (l.filterMap g).length
  | [], _ => rfl
  | a :: rest, same => by
    have tail := length_filterMap_congr (l := rest) fun b m => same b (List.mem_cons_of_mem _ m)
    have head := same a List.mem_cons_self
    cases hf : f a <;> cases hg : g a <;> simp_all

/-- RFC 8446 sections 4.4.4 and 6.1: application data received and handed
over at once, when the application may already read. -/
theorem Agree.receiveData {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {tr : List Tls.RuntimeStep} (agree : Agree w k cfg c tr) (running : c.failed = false)
    (reading : c.readClosed = false) (uncanceled : c.readCanceled = false)
    (allowed : Tls.MainComplete (hist tr) ∨
      (fromServerOf cfg = true ∧ Tls.HistoryEarlyAccepted (hist tr)))
    (v : SameView c d) (snap : List Bytes) :
    Agree w k cfg d (pushAll snap tr [.receiveData]) := by
  have clean := agree.cleanWire running
  have noFail := no_fails_of_running agree running
  have noClosure : ∀ y ∈ tr, ∀ a, y.event = .receiveAlert a → ¬ Tls.Alert.IsClosure a.description := by
    intro y mem a ev close
    rcases agree.closure y mem a ev close with h | h <;> simp_all
  let x1 : Tls.RuntimeStep := ⟨.receiveApplicationData, snap⟩
  let x2 : Tls.RuntimeStep := ⟨.deliverApplicationData tr.length, snap⟩
  have shape : pushAll snap tr [.receiveData] = tr ++ [x1] ++ [x2] := by
    simp [pushAll, push, Obs.steps, x1, x2]
  have facts1 : Tls.TraceFacts (fromServerOf cfg) (fixedBy w cfg) (tr ++ [x1]) := by
    refine agree.facts.snoc (fun _ _ => runtimeLocal_plain (Or.inr (Or.inr (Or.inl rfl)))
      (fun h => absurd (fails_snoc_iff noFail h) (by simp [x1, Tls.RuntimeEvent.Fails])))
      (fun r h => by cases h) ?_
    intro early limit compat ev h
    rw [wireOf_plain (by intro r h; cases h)] at h
    cases h
    exact wireAllowed_passive (agree.facts.wire early limit compat.of_snoc) clean (fun h => h)
      (by intro h; cases h) (by intro r h; cases h) (by intro n h; cases h)
      (by intro t r h; cases h)
  have wire1 := Tls.runtimeWireEvents_snoc (fromServerOf cfg) x1 agree.facts.ordered
  have wire1' : wireOfTrace cfg (tr ++ [x1]) = wireOfTrace cfg tr ++ [.recvApplicationData] := by
    unfold wireOfTrace; rw [wire1]; rfl
  have countEq : (((tr ++ [x1] ++ [x2]).take tr.length).filterMap
      fun prior => prior.event.wireEvent (fromServerOf cfg)).length = (wireOfTrace cfg tr).length := by
    rw [List.append_assoc, List.take_left' rfl]
    unfold wireOfTrace Tls.runtimeWireEvents
    exact (length_filterMap_congr (fun step _ => by
      split <;> simp_all [Tls.RuntimeEvent.wireEvent]))
  have facts2 : Tls.TraceFacts (fromServerOf cfg) (fixedBy w cfg) (tr ++ [x1] ++ [x2]) := by
    refine facts1.snoc ?_ (fun r h => by cases h; simp) ?_
    · intro tc client
      unfold Tls.RuntimeLocal
      rw [take_snoc_length]
      have clean1 : ∀ y ∈ tr ++ [x1], ¬ y.event.Fails := by
        intro y m
        rcases members_snoc m with m | rfl
        · exact noFail y m
        · simp [x1, Tls.RuntimeEvent.Fails]
      refine ⟨fun h => absurd (fails_snoc_iff clean1 h) (by simp [Tls.RuntimeEvent.Fails]),
        fun h => (by cases h), fun r h => ?_, fun _ _ _ _ _ e h => (by cases h),
        fun h => (by cases h), fun _ h => (by cases h), fun h => (by cases h),
        fun _ _ h => (by cases h), fun h => (by cases h), fun _ h => (by cases h),
        fun _ h => (by cases h)⟩
      · cases h
        refine ⟨by simp, ⟨x1, by simp, rfl⟩, ?_⟩
        rw [show Tls.runtimeHistory (tr ++ [x1]) = hist tr by
          unfold hist; rw [Tls.runtimeHistory_snoc]; simp [x1]]
        exact allowed
    · intro early limit compat ev h
      unfold Tls.wireOf at h
      simp only [x2] at h
      cases h
      rw [show Tls.runtimeWireEvents (fromServerOf cfg) (tr ++ [x1]) =
        wireOfTrace cfg tr ++ [.recvApplicationData] from wire1', countEq]
      have old := facts1.wire early limit compat.of_snoc
      rw [show Tls.runtimeWireEvents (fromServerOf cfg) (tr ++ [x1]) =
        wireOfTrace cfg tr ++ [.recvApplicationData] from wire1'] at old
      have get : ∀ (i : Nat) (e : Tls.Ev), (wireOfTrace cfg tr ++ [Tls.Ev.recvApplicationData])[i]? =
          some e → (wireOfTrace cfg tr)[i]? = some e ∨ e = .recvApplicationData := by
        intro i e h
        rcases Tls.getElem?_snoc h with ⟨_, h⟩ | ⟨_, rfl⟩
        · exact Or.inl h
        · exact Or.inr rfl
      refine ⟨?_, ?_, fun _ _ _ _ h => h, fun h => (by cases h), ?_, ?_, fun a h => (by cases h),
        fun n h => (by cases h), limit_quiet old (by intro n h; cases h), fun r h => (by cases h),
        fun n h => (by cases h), fun t r h => (by cases h), (by intro h; cases h)⟩
      · intro i a h err
        rcases get i _ h with h | h
        · exact absurd err (clean.1 i a h)
        · cases h
      · intro i a h err
        rcases get i _ h with h | h
        · exact absurd err (clean.2.1 i a h)
        · cases h
      · intro i h
        rcases get i _ h with h | h
        · exact absurd h (clean.2.2 i)
        · cases h
      · intro r h
        cases h
        refine ⟨by simp, by simp, ?_⟩
        intro i a h close
        rcases get i _ h with h | h
        · obtain ⟨y, mem, ev⟩ := wire_source h (by intro r h; cases h)
          exact absurd close (noClosure y mem a (wireEvent_recvAlert ev))
        · cases h
  rw [shape]
  have hist2 : hist (tr ++ [x1] ++ [x2]) = hist tr := by
    unfold hist; rw [Tls.runtimeHistory_snoc, Tls.runtimeHistory_snoc]; simp [x1, x2]
  have wire2 : wireOfTrace cfg (tr ++ [x1] ++ [x2]) =
      wireOfTrace cfg tr ++ [.recvApplicationData, .deliver (wireOfTrace cfg tr).length] := by
    unfold wireOfTrace
    rw [Tls.runtimeWireEvents_snoc _ x2 facts1.ordered]
    rw [show Tls.runtimeWireEvents (fromServerOf cfg) (tr ++ [x1]) =
      wireOfTrace cfg tr ++ [.recvApplicationData] from wire1']
    unfold Tls.wireOf
    simp only [x2, countEq]
    simp
  refine ⟨facts2, fun f => (by rw [v.failed, running] at f; cases f), ?_, ?_, ?_, ?_⟩
  · intro y mem f
    rcases members_snoc mem with mem | rfl
    · rcases members_snoc mem with mem | rfl
      · exact absurd f (noFail y mem)
      · simp [x1, Tls.RuntimeEvent.Fails] at f
    · simp [x2, Tls.RuntimeEvent.Fails] at f
  · intro y mem a ev close
    rcases members_snoc mem with mem | rfl
    · rcases members_snoc mem with mem | rfl
      · rw [v.writeClosed]; exact agree.closeNotify y mem a ev close
      · cases ev
    · cases ev
  · intro y mem a ev close
    rcases members_snoc mem with mem | rfl
    · rcases members_snoc mem with mem | rfl
      · exact absurd close (noClosure y mem a ev)
      · cases ev
    · cases ev
  · intro r
    rw [v.failed] at r
    exact ((agree.running r).sameView v).extend hist2 _ wire2 (by
      intro ev mem; simp at mem; rcases mem with rfl | rfl <;> simp)

/-! ## Received alerts -/

/-- Pushing a received alert. -/
theorem Agree.alertFacts {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {tr : List Tls.RuntimeStep} (agree : Agree w k cfg c tr) (running : c.failed = false)
    (a : Tls.AlertMsg) (snap : List Bytes) (hsnap : Tls.Alert.IsError a.description → snap = []) :
    Tls.TraceFacts (fromServerOf cfg) (fixedBy w cfg) (push snap tr (.receiveAlert a)) := by
  have clean := agree.cleanWire running
  have noFail := no_fails_of_running agree running
  refine agree.facts.pushPlain snap (.receiveAlert a) (by intro h; cases h) (by intro r h; cases h)
    (fun _ _ => runtimeLocal_plain (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))))
      (fun h => hsnap (fails_snoc_iff noFail h))) ?_
  intro early limit _ old ev h
  cases h
  exact wireAllowed_passive old clean (fun h => h) (by intro h; cases h) (by intro r h; cases h)
    (by intro n h; cases h) (by intro t r h; cases h)

/-- A received closure alert, with the read side closed or canceled after it. -/
theorem Agree.peerClosureAlert {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {tr : List Tls.RuntimeStep} (agree : Agree w k cfg c tr) (running : c.failed = false)
    (a : Tls.AlertMsg) (closure : Tls.Alert.IsClosure a.description) (snap : List Bytes)
    (failed : d.failed = false) (writeClosed : d.writeClosed = c.writeClosed)
    (stops : d.readClosed = true ∨ d.readCanceled = true)
    (keeps : c.readClosed = true ∨ c.readCanceled = true → d.readClosed = true ∨ d.readCanceled = true)
    (run : Running w k cfg c tr → Running w k cfg d tr) :
    Agree w k cfg d (push snap tr (.receiveAlert a)) := by
  have facts := agree.alertFacts running a snap (fun err => absurd closure err)
  have noFail := no_fails_of_running agree running
  have shape := push_single snap tr (.receiveAlert a) (by intro h; cases h)
  have wireSame := wireOfTrace_push agree.facts snap (.receiveAlert a) (by intro h; cases h)
    (by intro r h; cases h)
  have histSame : hist (push snap tr (.receiveAlert a)) = hist tr := by
    rw [hist_push _ _ _ (by intro h; cases h)]; simp
  refine ⟨facts, fun f => (by rw [failed] at f; cases f), ?_, ?_, ?_, fun _ => ?_⟩
  · intro y mem f
    rw [shape] at mem
    rcases members_snoc mem with mem | rfl
    · exact absurd f (noFail y mem)
    · exact absurd closure f
  · intro y mem b ev close
    rw [shape] at mem
    rcases members_snoc mem with mem | rfl
    · rw [writeClosed]; exact agree.closeNotify y mem b ev close
    · cases ev
  · intro y mem b ev close
    rw [shape] at mem
    rcases members_snoc mem with mem | rfl
    · exact keeps (agree.closure y mem b ev close)
    · exact stops
  · exact (run (agree.running running)).extend histSame [.recvAlert a] (by rw [wireSame]; rfl)
      (by intro ev mem; simp at mem; subst mem; simp)

/-- RFC 8446 section 6.1: a peer's close_notify closes the read side and
reports the end of data. -/
theorem Agree.peerClosure {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {tr : List Tls.RuntimeStep} (agree : Agree w k cfg c tr) (running : c.failed = false)
    (a : Tls.AlertMsg) (zero : a.description = 0) (snap : List Bytes) :
    Agree w k cfg { c with readClosed := true, incomingFragment := [] }
      (pushAll snap tr [.receiveAlert a, .endOfData]) := by
  have closure : Tls.Alert.IsClosure a.description := Or.inl zero
  have agree1 := agree.peerClosureAlert (d := { c with readClosed := true, incomingFragment := [] })
    running a closure snap running rfl (Or.inl rfl) (fun _ => Or.inl rfl)
    (fun run => run.runView ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)
  have noFail := no_fails_of_running agree running
  have shape := push_single snap tr (.receiveAlert a) (by intro h; cases h)
  rw [pushAll_cons, pushAll_cons, pushAll_nil]
  refine agree1.pushQuiet snap .endOfData trivial fun _ _ =>
    runtimeLocal_quiet trivial ?_ (by intro h; cases h) (by intro _ h; cases h) ?_
      (by intro _ _ h; cases h)
  · intro y mem
    rw [shape] at mem
    rcases members_snoc mem with mem | rfl
    · exact noFail y mem
    · exact fun f => f closure
  · intro _
    exact ⟨⟨.receiveAlert a, snap⟩, by rw [shape]; simp [Obs.event], a, rfl, zero⟩

/-- RFC 8446 section 6.1: user_canceled stops delivering application data;
reading continues so that the close_notify after it can still arrive. -/
theorem Agree.peerCanceled {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {tr : List Tls.RuntimeStep} (agree : Agree w k cfg c tr) (running : c.failed = false)
    (a : Tls.AlertMsg) (ninety : a.description = 90) (snap : List Bytes) :
    Agree w k cfg { c with readCanceled := true } (pushAll snap tr [.receiveAlert a]) :=
  agree.peerClosureAlert running a (Or.inr ninety) snap running rfl (Or.inr rfl)
    (fun h => by rcases h with h | h <;> simp [h])
    (fun run => run.runView ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)

/-- RFC 8446 section 6: a received error alert ends the connection. -/
theorem Agree.peerFatal {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {tr : List Tls.RuntimeStep} (agree : Agree w k cfg c tr) (running : c.failed = false)
    (a : Tls.AlertMsg) (error : Tls.Alert.IsError a.description) :
    Agree w k cfg (TlsEngine.erase c) (pushAll [] tr [.receiveAlert a, .closeWrite]) := by
  have facts := agree.alertFacts running a [] (fun _ => rfl)
  have wireSame := wireOfTrace_push agree.facts [] (.receiveAlert a) (by intro h; cases h)
    (by intro r h; cases h)
  rw [pushAll_cons, pushAll_cons, pushAll_nil]
  refine Agree.erase c (facts.pushPlain [] .closeWrite (by intro h; cases h) (by intro r h; cases h)
    (fun _ _ => runtimeLocal_plain (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      (fun _ => rfl)) ?_)
  intro early limit _ old ev h
  cases h
  refine wireAllowed_close old (Or.inr ⟨(wireOfTrace cfg tr).length, a, ?_, Or.inr ⟨?_, error⟩⟩)
  · change _ < (wireOfTrace cfg _).length
    rw [wireSame]; simp [Obs.event, Tls.RuntimeEvent.wireEvent]
  · change (wireOfTrace cfg _)[_]? = _
    rw [wireSame]; simp [Obs.event, Tls.RuntimeEvent.wireEvent]

/-! ## Records -/

theorem AbortL.agreeAt {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {a : UInt8}
    {effects : List Effect} {obs : List Obs} {tr : List Tls.RuntimeStep} {snap : List Bytes}
    (abort : AbortL w k cfg c a d effects obs) (agree : Agree w k cfg c tr)
    (running : c.failed = false) (code : ErrorCode a) (hsnap : d.failed = true → snap = []) :
    Agree w k cfg d (pushAll snap tr obs) := by
  obtain ⟨rfl, result⟩ := AbortL.agree agree running code.isError abort
  rw [hsnap rfl]
  exact result

theorem ConsumeL.agree {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {bytes : Bytes}
    {effects : List Effect} {obs : List Obs} (consumed : ConsumeL w k cfg c bytes d effects obs work)
    {tr : List Tls.RuntimeStep} {snap : List Bytes} (agree : Agree w k cfg c tr)
    (running : c.failed = false) (reading : c.readClosed = false)
    (uncanceled : c.readCanceled = false) (ext : CodecExtensions w)
    (hsnap : d.failed = true → snap = []) :
    Agree w k cfg d (pushAll snap tr obs) := by
  induction consumed generalizing tr with
  | empty c => exact agree.otherFields ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ running
  | «prefix» c bytes _ _ => exact agree.otherFields ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ running
  | message c d e bytes frame rest m first tail obs _ _ _ received _ ih =>
    cases received with
    | accept phase order checked _ =>
      have peer : cfg.side.peer ≠ cfg.side := by cases cfg.side <;> decide
      have agree1 := agree.commit running ext order checked (fun h => absurd h peer)
        (fun _ => ⟨reading, uncanceled⟩) snap
      rw [pushAll_append]
      exact ih agree1 (by rw [commit_failed]; exact running)
        (by rw [commit_readClosed]; exact reading) (by rw [commit_readCanceled]; exact uncanceled)
        hsnap
  | malformed c d bytes frame rest effects obs _ _ abort =>
    exact abort.agreeAt agree running (by decide) hsnap
  | unknown c d bytes frame rest effects obs _ _ abort =>
    exact abort.agreeAt agree running (by decide) hsnap
  | rejected c d bytes frame rest m a effects obs _ _ faulted abort =>
    exact abort.agreeAt agree running (fault_errorCode (handshakeChecks_codes _ _ _ _ _ _) faulted) hsnap
  | boundary c d bytes frame rest m effects obs _ _ _ _ abort =>
    exact abort.agreeAt agree running (by decide) hsnap
  | optional c d bytes frame rest m a effects obs _ _ faulted abort =>
    obtain ⟨_, rfl, _⟩ := faulted
    exact abort.agreeAt agree running (by decide) hsnap

/-- What the record layer allows a delivered application record. -/
def DataAllowed (cfg : Config) (tr : List Tls.RuntimeStep) : Prop :=
  Tls.MainComplete (hist tr) ∨ (fromServerOf cfg = true ∧ Tls.HistoryEarlyAccepted (hist tr))

theorem Agree.dataAllowed {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {tr : List Tls.RuntimeStep} (agree : Agree w k cfg c tr) (running : c.failed = false)
    (reads : ReadsRecords cfg c)
    (allowed : appAllowed cfg c false ∨ earlyAllowed cfg c false) : DataAllowed cfg tr := by
  have run := agree.running running
  unfold appAllowed earlyAllowed at allowed
  unfold ReadsRecords at reads
  simp only [Bool.false_eq_true, ite_false] at allowed
  cases hs : cfg.side with
  | client =>
    simp only [hs, ite_true, reduceCtorEq, false_and, or_false] at allowed
    have cf : c.clientFinished = true := by
      cases h : c.clientFinished
      · exact absurd ⟨hs, allowed, h⟩ reads.1
      · rfl
    exact Or.inl (run.clientFinished cf)
  | server =>
    simp only [hs, reduceCtorEq, ite_false, true_and] at allowed
    rcases allowed with ⟨cf, _⟩ | ⟨accepted, _⟩
    · exact Or.inl (run.clientFinished cf)
    · exact Or.inr ⟨by simp [fromServerOf, hs], run.earlyAccepted hs accepted⟩

theorem DeliverL.agree {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {kind : UInt8}
    {bytes : Bytes} {effects : List Effect} {obs : List Obs}
    (delivered : DeliverL w k cfg c kind bytes d effects obs)
    {tr : List Tls.RuntimeStep} {snap : List Bytes} (agree : Agree w k cfg c tr)
    (running : c.failed = false) (reading : c.readClosed = false) (reads : ReadsRecords cfg c)
    (ext : CodecExtensions w) (hsnap : d.failed = true → snap = []) :
    Agree w k cfg d (pushAll snap tr obs) := by
  cases delivered with
  | handshake _ _ _ _ _ uncanceled _ consumed =>
    exact consumed.agree agree running reading uncanceled ext hsnap
  | application _ good uncanceled =>
    have allowed := good ((23 = 23 → appAllowed cfg c false ∨ earlyAllowed cfg c false), 10)
      (by simp [contentChecks]) rfl
    apply agree.receiveData running reading uncanceled
      (agree.dataAllowed running reads allowed)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | canceledData => exact agree
  | closure _ a _ _ zero => exact agree.peerClosure running a zero snap
  | canceled _ a _ _ ninety => exact agree.peerCanceled running a ninety snap
  | fatal _ a _ _ notZero notNinety =>
    rw [hsnap rfl]
    exact agree.peerFatal running a (ErrorCode.isError ⟨notZero, notNinety⟩)
  | rejected _ _ _ a _ _ _ faulted abort =>
    exact abort.agreeAt agree running (fault_errorCode (contentChecks_codes _ _ _ _ _) faulted) hsnap
  | canceledRejected _ _ _ a _ _ _ _ faulted abort =>
    exact abort.agreeAt agree running (fault_errorCode (shapeChecks_codes _ _ _) faulted) hsnap

theorem ReceiveRecordL.agree {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {r : TLSPlaintext} {effects : List Effect} {obs : List Obs}
    (received : ReceiveRecordL w k cfg c r d effects obs)
    {tr : List Tls.RuntimeStep} {snap : List Bytes} (agree : Agree w k cfg c tr)
    (running : c.failed = false) (reading : c.readClosed = false) (reads : ReadsRecords cfg c)
    (ext : CodecExtensions w) (hsnap : d.failed = true → snap = []) :
    Agree w k cfg d (pushAll snap tr obs) := by
  have bumped : ∀ c', SameView c c' → Agree w k cfg c' tr := fun c' v => agree.otherFields v running
  cases received with
  | ccs => exact agree
  | plain _ _ _ _ _ _ _ delivered =>
    exact delivered.agree agree running reading reads ext hsnap
  | encrypted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ delivered =>
    have v : SameView c (bumpRead cfg { c with earlySkipEnded := true }) := by
      unfold bumpRead; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl⟩
    refine delivered.agree (bumped _ v) (by rw [v.failed]; exact running)
      (by rw [v.readClosed]; exact reading) ?_ ext hsnap
    unfold ReadsRecords bumpRead at *
    split <;> exact reads
  | badHeader _ _ a _ _ faulted _ abort =>
    exact abort.agreeAt agree running (fault_errorCode (recordChecks_codes _ _ _) faulted) hsnap
  | badMac _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.agreeAt agree running (by decide) hsnap
  | badInner _ _ _ _ a _ _ _ _ _ _ which abort =>
    refine abort.agreeAt agree running ?_ hsnap
    split at which
    · rw [which]; decide
    · rw [which.2]; decide
  | skip =>
    exact agree.otherFields
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ running
  | skipExceeded _ _ _ _ _ _ _ _ abort => exact abort.agreeAt agree running (by decide) hsnap
  | exhausted _ _ _ _ _ abort => exact abort.agreeAt agree running (by decide) hsnap

/-! ## Local sends and endings -/

/-- RFC 8446 section 6.2: fatal termination without an alert to send. -/
theorem Agree.terminate {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {tr : List Tls.RuntimeStep} (agree : Agree w k cfg c tr) (running : c.failed = false) :
    Agree w k cfg (TlsEngine.erase c) (pushAll [] tr [.fatal, .closeWrite]) := by
  have clean := agree.cleanWire running
  have noFail := no_fails_of_running agree running
  have facts := agree.facts.pushPlain [] .fatal (by intro h; cases h) (by intro r h; cases h)
    (fun _ _ => runtimeLocal_plain (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      (fun _ => rfl)) (by
      intro early limit _ old ev h
      cases h
      exact wireAllowed_passive old clean (fun h => h) (by intro h; cases h) (by intro r h; cases h)
        (by intro n h; cases h) (by intro t r h; cases h))
  have wireSame := wireOfTrace_push agree.facts [] .fatal (by intro h; cases h)
    (by intro r h; cases h)
  rw [pushAll_cons, pushAll_cons, pushAll_nil]
  refine Agree.erase c (facts.pushPlain [] .closeWrite (by intro h; cases h) (by intro r h; cases h)
    (fun _ _ => runtimeLocal_plain (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      (fun _ => rfl)) ?_)
  intro early limit _ old ev h
  cases h
  refine wireAllowed_close old (Or.inl ⟨(wireOfTrace cfg tr).length, ?_, ?_⟩)
  · change _ < (wireOfTrace cfg _).length
    rw [wireSame]; simp [Obs.event, Tls.RuntimeEvent.wireEvent]
  · change (wireOfTrace cfg _)[_]? = _
    rw [wireSame]; simp [Obs.event, Tls.RuntimeEvent.wireEvent]

theorem SendRecord.sameView {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {kind : UInt8}
    {bytes wire : Bytes} (sent : SendRecord w k cfg c kind bytes d wire) : SameView c d := by
  have same := sent.same
  unfold SameButWrite at same
  rw [same]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SendChunks.sameView {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {bytes : Bytes} {effects : List Effect} (sent : SendChunks w k cfg c bytes d effects) :
    SameView c d := by
  have same := sent.same
  unfold SameButWrite at same
  rw [same]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem commit_sameView {w : Codec} {k : Crypto} {cfg : Config} {c d : State} (s : Side) (m : Body)
    (phase : Phase) (same : SameButWrite c d) :
    SameView (commitMessage w k cfg c s m phase) (commitMessage w k cfg d s m phase) := by
  unfold SameButWrite at same
  rw [same]
  constructor <;>
    simp only [commit_failed, commit_readClosed, commit_readCanceled, commit_writeClosed,
      commit_firstHello, commit_hello, commit_retry, commitMessage_phase, commit_earlyOffered,
      commit_serverFinished, commit_clientFinished, commit_earlyAccepted, commit_initialRequest,
      commit_earlyEnded, commit_earlySent, commit_updatePending, commit_ticketNonces]

/-- One application record this endpoint sends: the handshake history is
unchanged and the early bytes grow by its length until the local Finished. -/
theorem Running.extendData {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {tr tr' : List Tls.RuntimeStep} (run : Running w k cfg c tr) (v : RunView c d)
    (same : hist tr' = hist tr) (n : Nat)
    (grown : wireOfTrace cfg tr' = wireOfTrace cfg tr ++ [.sendApplicationData n])
    (early : TlsEngine.localFinished cfg c = false → d.earlySent = c.earlySent + n)
    (none_ : (cfg.side = .server ∨ d.hello = none) → d.earlySent = 0) :
    Running w k cfg d tr' := by
  have head : Tls.headHello tr' = Tls.headHello tr := by
    unfold Tls.headHello; rw [show Tls.runtimeHistory tr' = Tls.runtimeHistory tr from same]
  have lf : TlsEngine.localFinished cfg d = TlsEngine.localFinished cfg c := by
    simp [TlsEngine.localFinished, v.serverFinished, v.clientFinished]
  exact {
    firstHello := by rw [v.firstHello, head]; exact run.firstHello
    hello := by rw [v.hello, same]; exact run.hello
    sameHello := by rw [v.retry, v.hello, v.firstHello]; exact run.sameHello
    startPhase := by rw [v.phase, v.firstHello]; exact run.startPhase
    retryPhase := by rw [v.phase, v.retry]; exact run.retryPhase
    noRetry := by rw [v.retry, same]; exact run.noRetry
    retryOk := by rw [v.retry, v.firstHello, same]; exact run.retryOk
    retriedHello := by rw [v.retry, v.firstHello, v.phase, v.hello]; exact run.retriedHello
    serverNonces := by rw [v.ticketNonces, same]; exact run.serverNonces
    helloDecodes := by rw [v.hello]; exact run.helloDecodes
    helloQuic := by rw [v.hello]; exact run.helloQuic
    firstOffer := by rw [v.firstHello]; exact run.firstOffer
    earlyOffered := by rw [v.earlyOffered, v.hello]; exact run.earlyOffered
    ownFinished := by rw [lf, same]; exact run.ownFinished
    clientFinished := by rw [v.clientFinished, same]; exact run.clientFinished
    serverFinished := by rw [v.serverFinished, same]; exact run.serverFinished
    clientAfterServer := by rw [v.clientFinished, v.serverFinished]; exact run.clientAfterServer
    afterServer := by rw [v.phase, v.serverFinished]; exact run.afterServer
    helloPhase := by rw [v.phase, v.hello]; exact run.helloPhase
    connected := by rw [v.phase, v.clientFinished]; exact run.connected
    earlyAccepted := by rw [v.earlyAccepted, same]; exact run.earlyAccepted
    requests := by rw [v.clientFinished, v.initialRequest, same]; exact run.requests
    earlyEnded := by rw [v.earlyEnded, same]; exact run.earlyEnded
    earlyBytes := by
      intro notFinished
      rw [lf] at notFinished
      rw [grown, earlyAppDataBytes_append, early notFinished, ← run.earlyBytes notFinished]
      simp [run.noFinished notFinished, Tls.earlyAppDataBytes]
    earlyNone := none_
    keyUpdate := by
      intro pending i hi
      rw [v.updatePending] at pending
      rw [grown] at hi ⊢
      rcases Nat.lt_or_ge i (wireOfTrace cfg tr).length with lt | ge
      · rw [List.getElem?_append_left lt] at hi
        obtain ⟨j, ij, jl, hj⟩ := run.keyUpdate pending i hi
        exact ⟨j, ij, by simp; omega, by rw [List.getElem?_append_left jl]; exact hj⟩
      · rw [List.getElem?_append_right ge] at hi
        have := List.mem_of_getElem? hi
        simp at this
    noFinished := by
      intro notFinished
      rw [lf] at notFinished
      rw [grown]
      rintro ⟨r, mem⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact run.noFinished notFinished ⟨r, mem⟩
      · simp at mem }

/-- RFC 8446 sections 2, 4.2.10, 4.6.1 and 4.6.3: one application record this
endpoint sends. -/
theorem Agree.sendData {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {tr : List Tls.RuntimeStep} (agree : Agree w k cfg c tr) (running : c.failed = false)
    (bytes : Bytes) (snap : List Bytes)
    (v : RunView c d) (failed : d.failed = false) (writeClosed : d.writeClosed = c.writeClosed)
    (readStop : c.readClosed = true ∨ c.readCanceled = true →
      d.readClosed = true ∨ d.readCanceled = true)
    (wireOk : ∀ early limit, Tls.Compat early limit (fixedBy w cfg)
      (tr ++ [⟨.sendApplicationData bytes, snap⟩]) →
      Tls.TraceOk early limit (wireOfTrace cfg tr) →
      Tls.WireAllowed early limit (wireOfTrace cfg tr) (.sendApplicationData bytes.length))
    (early : TlsEngine.localFinished cfg c = false → d.earlySent = c.earlySent + bytes.length)
    (none_ : (cfg.side = .server ∨ d.hello = none) → d.earlySent = 0) :
    Agree w k cfg d (pushAll snap tr [.sendData bytes]) := by
  have noFail := no_fails_of_running agree running
  have facts := agree.facts.pushPlain snap (.sendData bytes) (by intro h; cases h)
    (by intro r h; cases h)
    (fun _ _ => runtimeLocal_plain (Or.inr (Or.inl ⟨bytes, rfl⟩))
      (fun h => absurd (fails_snoc_iff noFail h) (by simp [Obs.event, Tls.RuntimeEvent.Fails])))
    (by intro early limit compat old ev h; cases h; exact wireOk early limit compat old)
  have shape := push_single snap tr (.sendData bytes) (by intro h; cases h)
  have wireSame := wireOfTrace_push agree.facts snap (.sendData bytes) (by intro h; cases h)
    (by intro r h; cases h)
  have histSame : hist (push snap tr (.sendData bytes)) = hist tr := by
    rw [hist_push _ _ _ (by intro h; cases h)]; simp
  rw [pushAll_cons, pushAll_nil]
  refine ⟨facts, fun f => (by rw [failed] at f; cases f), ?_, ?_, ?_, fun _ => ?_⟩
  · intro y mem f
    rw [shape] at mem
    rcases members_snoc mem with mem | rfl
    · exact absurd f (noFail y mem)
    · simp [Obs.event, Tls.RuntimeEvent.Fails] at f
  · intro y mem b ev close
    rw [shape] at mem
    rcases members_snoc mem with mem | rfl
    · rw [writeClosed]; exact agree.closeNotify y mem b ev close
    · cases ev
  · intro y mem b ev close
    rw [shape] at mem
    rcases members_snoc mem with mem | rfl
    · exact readStop (agree.closure y mem b ev close)
    · cases ev
  · exact (agree.running running).extendData v histSame bytes.length
      (by rw [wireSame]; rfl) early none_

/-! ## Every step -/

theorem AbortL.erased {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {a : UInt8}
    {effects : List Effect} {obs : List Obs} (h : AbortL w k cfg c a d effects obs) :
    d = TlsEngine.erase c := by
  cases h <;> rfl

theorem failed_secrets_of_abort {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {a : UInt8}
    {effects : List Effect} {obs : List Obs} (h : AbortL w k cfg c a d effects obs) :
    d.failed = true → secretsOf d = [] := fun _ => by rw [h.erased]; exact secretsOf_erase c

theorem ConsumeL.failedSecrets {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {bytes : Bytes} {effects : List Effect} {obs : List Obs}
    (h : ConsumeL w k cfg c bytes d effects obs work) (running : c.failed = false) :
    d.failed = true → secretsOf d = [] := by
  induction h with
  | empty c => intro f; simp [running] at f
  | «prefix» c bytes _ _ => intro f; simp [running] at f
  | message c d e bytes frame rest m first tail obs _ _ _ received _ ih =>
    cases received with
    | accept phase _ _ _ => exact ih (by rw [commit_failed]; exact running)
  | malformed _ _ _ _ _ _ _ _ _ abort => exact failed_secrets_of_abort abort
  | unknown _ _ _ _ _ _ _ _ _ abort => exact failed_secrets_of_abort abort
  | rejected _ _ _ _ _ _ _ _ _ _ _ _ abort => exact failed_secrets_of_abort abort
  | boundary _ _ _ _ _ _ _ _ _ _ _ _ abort => exact failed_secrets_of_abort abort
  | optional _ _ _ _ _ _ _ _ _ _ _ _ abort => exact failed_secrets_of_abort abort

theorem DeliverL.failedSecrets {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {kind : UInt8} {bytes : Bytes} {effects : List Effect} {obs : List Obs}
    (h : DeliverL w k cfg c kind bytes d effects obs) (running : c.failed = false) :
    d.failed = true → secretsOf d = [] := by
  cases h with
  | handshake _ _ _ _ _ _ _ consumed => exact consumed.failedSecrets running
  | rejected _ _ _ _ _ _ _ _ abort => exact failed_secrets_of_abort abort
  | canceledRejected _ _ _ _ _ _ _ _ _ abort => exact failed_secrets_of_abort abort
  | fatal => intro _; exact secretsOf_erase c
  | _ => intro f; simp [running] at f

theorem ReceiveRecordL.failedSecrets {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {r : TLSPlaintext} {effects : List Effect} {obs : List Obs}
    (h : ReceiveRecordL w k cfg c r d effects obs) (running : c.failed = false) :
    d.failed = true → secretsOf d = [] := by
  cases h with
  | plain _ _ _ _ _ _ _ delivered => exact delivered.failedSecrets running
  | encrypted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ delivered =>
    exact delivered.failedSecrets (by unfold bumpRead; split <;> exact running)
  | badHeader _ _ _ _ _ _ _ abort => exact failed_secrets_of_abort abort
  | badMac _ _ _ _ _ _ _ _ _ _ _ abort => exact failed_secrets_of_abort abort
  | badInner _ _ _ _ _ _ _ _ _ _ _ _ abort => exact failed_secrets_of_abort abort
  | skipExceeded _ _ _ _ _ _ _ _ abort => exact failed_secrets_of_abort abort
  | exhausted _ _ _ _ _ abort => exact failed_secrets_of_abort abort
  | _ => intro f; simp [running] at f

theorem LocalFlightL.agree {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect} {obs : List Obs}
    (flight : LocalFlightL w k cfg c messages d effects obs)
    {tr : List Tls.RuntimeStep} {snap : List Bytes} (agree : Agree w k cfg c tr)
    (running : c.failed = false) (open_ : c.writeClosed = false) (ext : CodecExtensions w) :
    Agree w k cfg d (pushAll snap tr obs) := by
  induction flight generalizing tr with
  | last c m phase order checked sender _ =>
    exact agree.commit running ext order checked (fun _ => ⟨sender, open_⟩)
      (fun h => absurd rfl h) snap
  | more c d m rest phase effects obs _ order checked sender _ _ ih =>
    rw [pushAll_append]
    exact ih (agree.commit running ext order checked (fun _ => ⟨sender, open_⟩)
      (fun h => absurd rfl h) snap) (by rw [commit_failed]; exact running)
      (by rw [commit_writeClosed]; exact open_)

/-- A closure alert this endpoint sends: close_notify or user_canceled. -/
theorem Agree.sendClosure {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {tr : List Tls.RuntimeStep} (agree : Agree w k cfg c tr) (running : c.failed = false)
    (open_ : c.writeClosed = false) (a : Tls.AlertMsg) (closure : Tls.Alert.IsClosure a.description)
    (ok : Tls.AlertSendOk a) (snap : List Bytes) (v : RunView c d)
    (sentEq : d.earlySent = c.earlySent) (failed : d.failed = false)
    (readClosed : d.readClosed = c.readClosed) (readCanceled : d.readCanceled = c.readCanceled)
    (closes : a.description = 0 → d.writeClosed = true) (writeClosed : c.writeClosed = true → d.writeClosed = true) :
    Agree w k cfg d (push snap tr (.sendAlert a)) := by
  have clean := agree.cleanWire running
  have noFail := no_fails_of_running agree running
  have facts := agree.facts.pushPlain snap (.sendAlert a) (by intro h; cases h) (by intro r h; cases h)
    (fun _ _ => runtimeLocal_plain (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))))
      (fun h => absurd (fails_snoc_iff noFail h) (fun f => f closure)))
    (by
      intro early limit _ old ev h
      cases h
      exact wireAllowed_sendAlert old clean (agree.openWire running open_) ok)
  have shape := push_single snap tr (.sendAlert a) (by intro h; cases h)
  have wireSame := wireOfTrace_push agree.facts snap (.sendAlert a) (by intro h; cases h)
    (by intro r h; cases h)
  have histSame : hist (push snap tr (.sendAlert a)) = hist tr := by
    rw [hist_push _ _ _ (by intro h; cases h)]; simp
  refine ⟨facts, fun f => (by rw [failed] at f; cases f), ?_, ?_, ?_, fun _ => ?_⟩
  · intro y mem f
    rw [shape] at mem
    rcases members_snoc mem with mem | rfl
    · exact absurd f (noFail y mem)
    · exact absurd closure f
  · intro y mem b ev close
    rw [shape] at mem
    rcases members_snoc mem with mem | rfl
    · exact writeClosed (agree.closeNotify y mem b ev close)
    · cases ev; exact closes close
  · intro y mem b ev close
    rw [shape] at mem
    rcases members_snoc mem with mem | rfl
    · rw [readClosed, readCanceled]; exact agree.closure y mem b ev close
    · cases ev
  · exact ((agree.running running).runView v sentEq).extend histSame [.sendAlert a]
      (by rw [wireSame]; rfl) (by intro ev mem; simp at mem; subst mem; simp)

/-- A close after a sent close_notify. -/
theorem Agree.closeAfterNotify {w : Codec} {k : Crypto} {cfg : Config} {d : State}
    {tr : List Tls.RuntimeStep} (agree : Agree w k cfg d tr) (snap : List Bytes)
    (sent : ∃ x ∈ tr, ∃ a, x.event = .sendAlert a ∧ a.description = 0)
    (clean : ∀ y ∈ tr, ¬ y.event.Fails) :
    Agree w k cfg d (push snap tr .closeWrite) := by
  obtain ⟨x, xmem, a, xev, zero⟩ := sent
  have facts := agree.facts.pushPlain snap .closeWrite (by intro h; cases h) (by intro r h; cases h)
    (fun _ _ => runtimeLocal_plain (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      (fun h => absurd (fails_snoc_iff clean h) (by simp [Obs.event, Tls.RuntimeEvent.Fails])))
    (by
      intro early limit _ old ev h
      cases h
      obtain ⟨i, lt, hi⟩ := mem_wire_of_mem (cfg := cfg) xmem (by intro r h; rw [xev] at h; cases h)
        (by rw [xev]; rfl)
      exact wireAllowed_close old (Or.inr ⟨i, a, lt, Or.inl ⟨hi, Or.inl zero⟩⟩))
  have shape := push_single snap tr .closeWrite (by intro h; cases h)
  have wireSame := wireOfTrace_push agree.facts snap .closeWrite (by intro h; cases h)
    (by intro r h; cases h)
  have histSame : hist (push snap tr .closeWrite) = hist tr := by
    rw [hist_push _ _ _ (by intro h; cases h)]; simp
  refine ⟨facts, agree.erased, ?_, ?_, ?_, fun r => ?_⟩
  · intro y mem f
    rw [shape] at mem
    rcases members_snoc mem with mem | rfl
    · exact agree.fails y mem f
    · simp [Obs.event, Tls.RuntimeEvent.Fails] at f
  · intro y mem b ev close
    rw [shape] at mem
    rcases members_snoc mem with mem | rfl
    · exact agree.closeNotify y mem b ev close
    · cases ev
  · intro y mem b ev close
    rw [shape] at mem
    rcases members_snoc mem with mem | rfl
    · exact agree.closure y mem b ev close
    · cases ev
  · exact (agree.running r).extend histSame [.closeWrite] (by rw [wireSame]; rfl)
      (by intro ev mem; simp at mem; subst mem; simp)

/-- Tickets still cached after a clock tick. -/
theorem Agree.pushTickets {w : Codec} {k : Crypto} {cfg : Config} {d : State}
    (snap : List Bytes) (now : Nat) :
    ∀ (ps : List Psk) {tr : List Tls.RuntimeStep}, Agree w k cfg d tr →
      (∀ y ∈ tr, ¬ y.event.Fails) → (∀ p ∈ ps, now - p.issuedAt ≤ 604800 * 1000) →
      Agree w k cfg d (pushAll snap tr (ps.map fun p => .cacheTicket (ticketOf p) (now - p.issuedAt)))
  | [], _, agree, _, _ => agree
  | p :: rest, tr, agree, clean, ages => by
    rw [List.map_cons, pushAll_cons]
    have next := agree.pushQuiet snap (.cacheTicket (ticketOf p) (now - p.issuedAt)) trivial
      fun _ _ => runtimeLocal_quiet trivial clean (by intro h; cases h) (by intro _ h; cases h)
        (by intro h; cases h)
        (fun _ _ h => by cases h; exact ages p List.mem_cons_self)
    refine Agree.pushTickets snap now rest next ?_ (fun q m => ages q (List.mem_cons_of_mem _ m))
    intro y mem
    rw [push_single _ _ _ (by intro h; cases h)] at mem
    rcases members_snoc mem with mem | rfl
    · exact clean y mem
    · simp [Obs.event, Tls.RuntimeEvent.Fails]

/-! ## Wire rules for application data -/

/-- A configuration's ticket PSKs keep max_early_data_size within its 32-bit
wire field (RFC 8446 section 4.6.1); received tickets always do. -/
def PskLimits (cfg : Config) : Prop :=
  ∀ p ∈ cfg.psks, p.external = false → p.earlyLimit < 2 ^ 32

theorem wireEvent_sendHandshake {fs : Bool} {e : Tls.RuntimeEvent} {t : UInt8} {r : Option UInt8}
    (h : e.wireEvent fs = some (.sendHandshake t r)) :
    ∃ m : Tls.HandshakeEvent, e = .handshake m ∧ m.fromServer = fs ∧ m.body.msgType = t := by
  cases e <;> simp [Tls.RuntimeEvent.wireEvent] at h
  rename_i m
  split at h
  · rename_i same
    simp at h
    exact ⟨m, rfl, by simpa using same, h.1⟩
  · split at h <;> (try split at h) <;> simp at h

theorem wireEvent_recvRetry {fs : Bool} {e : Tls.RuntimeEvent}
    (h : e.wireEvent fs = some .recvRetry) :
    ∃ m : Tls.HandshakeEvent, ∃ sh, e = .handshake m ∧ m.fromServer ≠ fs ∧
      m.body = .serverHello sh ∧ sh.random = Tls.helloRetryRequestRandom := by
  cases e <;> simp [Tls.RuntimeEvent.wireEvent] at h
  rename_i m
  split at h
  · simp at h
  · rename_i other
    split at h
    · rename_i sh body
      split at h
      · rename_i isRetry
        exact ⟨m, sh, rfl, by simpa using other, body, by simpa using isRetry⟩
      · simp at h
    · simp at h

theorem Agree.appWire {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {tr : List Tls.RuntimeStep} (agree : Agree w k cfg c tr) (running : c.failed = false)
    (open_ : c.writeClosed = false) (allowed : appAllowed cfg c true) (len : Nat)
    (early : Bool) (limit : Option UInt32) (old : Tls.TraceOk early limit (wireOfTrace cfg tr)) :
    Tls.WireAllowed early limit (wireOfTrace cfg tr) (.sendApplicationData len) := by
  have run := agree.running running
  have clean := agree.cleanWire running
  unfold appAllowed at allowed
  simp only [ite_true] at allowed
  obtain ⟨_, notPending, finishedFlag⟩ := allowed
  have lf : TlsEngine.localFinished cfg c = true := by
    unfold TlsEngine.localFinished; split <;> simp_all
  obtain ⟨v, mem⟩ := run.ownFinished lf
  obtain ⟨i, lt, hi⟩ := finished_in_wire mem
  have fin : FinishedIn (wireOfTrace cfg tr) := ⟨none, List.mem_of_getElem? hi⟩
  refine ⟨fun i a h err => absurd err (clean.1 i a h), fun i a h err => absurd err (clean.2.1 i a h),
    fun i a h close => absurd close (agree.openWire running open_ i a h), fun h => (by cases h),
    fun i h => absurd h (clean.2.2 i), fun r h => (by cases h), fun a h => (by cases h),
    fun _ _ => Or.inl ⟨i, lt, hi⟩, ?_, fun r h => (by cases h), ?_, fun t r h => (by cases h),
    (by intro h; cases h)⟩
  · intro m hm
    rw [earlyAppDataBytes_append]
    simp only [fin, ite_true, Nat.add_zero]
    exact old.2.2.2.2.2.2.2.2.2.1 m hm
  · intro _ _ j hj
    obtain ⟨k', jk, kl, hk⟩ := run.keyUpdate notPending j hj
    exact ⟨k', jk, kl, hk⟩

theorem Agree.earlyWire {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {tr : List Tls.RuntimeStep} (agree : Agree w k cfg c tr) (running : c.failed = false)
    (supported : Supported w k cfg) (pskLimits : PskLimits cfg)
    (open_ : c.writeClosed = false) (allowed : earlyAllowed cfg c true) (bytes : Bytes)
    (budget : c.earlySent + bytes.length ≤ earlyLimit w cfg c) (snap : List Bytes)
    (early : Bool) (limit : Option UInt32)
    (compat : Tls.Compat early limit (fixedBy w cfg) (tr ++ [⟨.sendApplicationData bytes, snap⟩]))
    (old : Tls.TraceOk early limit (wireOfTrace cfg tr)) :
    Tls.WireAllowed early limit (wireOfTrace cfg tr) (.sendApplicationData bytes.length) := by
  have run := agree.running running
  have clean := agree.cleanWire running
  unfold earlyAllowed at allowed
  simp only [ite_true] at allowed
  obtain ⟨client, offered, noRetry, notEnded, _, notPending⟩ := allowed
  obtain ⟨ch, hello, has⟩ := run.earlyOffered offered
  have first : c.firstHello = some ch := (run.sameHello noRetry).symm.trans hello
  have head : Tls.headHello (tr ++ [⟨.sendApplicationData bytes, snap⟩]) = some ch := by
    unfold Tls.headHello
    rw [Tls.runtimeHistory_snoc]
    simp only [List.append_nil]
    exact run.firstHello.symm.trans first
  have fixed := compat ch head
  have hasExt := (has_iff ch.exts 42).mp has
  simp only [fixedBy, client, hasExt, and_self, ite_true, Prod.mk.injEq] at fixed
  obtain ⟨rfl, rfl⟩ := fixed
  have fs : fromServerOf cfg = false := by simp [fromServerOf, client]
  have chEvent : (⟨false, .clientHello ch⟩ : Tls.HandshakeEvent) ∈ hist tr := by
    have last := run.hello.symm.trans hello
    have mem := List.mem_of_getLast? last
    unfold Tls.historyClientHellos at mem
    obtain ⟨e, emem, he⟩ := List.mem_filterMap.mp mem
    obtain ⟨from_, body⟩ := e
    cases from_ <;> cases body <;> simp at he
    subst he; exact emem
  refine ⟨fun i a h err => absurd err (clean.1 i a h), fun i a h err => absurd err (clean.2.1 i a h),
    fun i a h close => absurd close (agree.openWire running open_ i a h), fun h => (by cases h),
    fun i h => absurd h (clean.2.2 i), fun r h => (by cases h), fun a h => (by cases h), ?_, ?_,
    fun r h => (by cases h), ?_, fun t r h => (by cases h), (by intro h; cases h)⟩
  · intro len h
    by_cases lf : TlsEngine.localFinished cfg c = true
    · obtain ⟨v, mem⟩ := run.ownFinished lf
      exact Or.inl (finished_in_wire mem)
    · refine Or.inr ⟨rfl, ?_, ?_, ?_⟩
      · unfold hist Tls.runtimeHistory at chEvent
        obtain ⟨x, xmem, hx⟩ := List.mem_filterMap.mp chEvent
        have ev : x.event = .handshake ⟨false, .clientHello ch⟩ := by revert hx; cases x.event <;> simp
        refine mem_wire_of_mem xmem (by intro r h; rw [ev] at h; cases h) ?_
        rw [ev, ← fs]
        simp [Tls.RuntimeEvent.wireEvent, Tls.Body.msgType, Tls.HsType.clientHello]
      · intro i _ hi
        obtain ⟨x, xmem, ev⟩ := wire_source hi (by intro r h; cases h)
        obtain ⟨m, hm, from_, msg⟩ := wireEvent_sendHandshake ev
        have body : m.body = .endOfEarlyData := by
          cases hb : m.body <;> simp [hb, Tls.Body.msgType, Tls.HsType.clientHello,
            Tls.HsType.serverHello, Tls.HsType.encryptedExtensions, Tls.HsType.certificateRequest,
            Tls.HsType.certificate, Tls.HsType.certificateVerify, Tls.HsType.finished,
            Tls.HsType.newSessionTicket, Tls.HsType.keyUpdate, Tls.HsType.endOfEarlyData] at msg ⊢
        apply run.earlyEnded notEnded
        unfold hist Tls.runtimeHistory
        refine List.mem_filterMap.mpr ⟨x, xmem, ?_⟩
        rw [hm]
        obtain ⟨mf, mb⟩ := m
        simp only at from_ body
        rw [fs] at from_
        subst from_; subst body
        rfl
      · intro i _ hi
        obtain ⟨x, xmem, ev⟩ := wire_source hi (by intro r h; cases h)
        obtain ⟨m, sh, hm, notFs, body, random⟩ := wireEvent_recvRetry ev
        apply run.noRetry noRetry sh _ (by rw [random, ← supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
        unfold hist Tls.runtimeHistory
        refine List.mem_filterMap.mpr ⟨x, xmem, ?_⟩
        rw [hm]
        obtain ⟨mf, mb⟩ := m
        simp only at notFs body
        rw [fs] at notFs
        have : mf = true := by simpa using notFs
        subst this; subst body
        rfl
  · intro m hm
    rw [earlyAppDataBytes_append]
    by_cases fin : FinishedIn (wireOfTrace cfg tr)
    · simp only [fin, ite_true, Nat.add_zero]
      exact old.2.2.2.2.2.2.2.2.2.1 m hm
    · simp only [fin, ite_false, Tls.earlyAppDataBytes, Nat.add_zero]
      have lf : TlsEngine.localFinished cfg c = false := by
        cases h : TlsEngine.localFinished cfg c
        · rfl
        · obtain ⟨v, mem⟩ := run.ownFinished h
          obtain ⟨i, _, hi⟩ := finished_in_wire mem
          exact absurd ⟨none, List.mem_of_getElem? hi⟩ fin
      rw [run.earlyBytes lf]
      obtain ⟨p, found, isLimit⟩ := Option.bind_eq_some_iff.mp hm
      have helloIs : helloOf c = ch := by simp [helloOf, hello]
      unfold earlyLimit at budget
      rw [helloIs, found] at budget
      simp only [Option.map_some, Option.getD_some] at budget
      unfold limitOf at isLimit
      split at isLimit
      · cases isLimit
      · rename_i notExternal
        simp only [Option.some.injEq] at isLimit
        subst isLimit
        have member : p ∈ cfg.psks := by
          unfold earlyPsk at found
          obtain ⟨identity, _, byId⟩ := Option.bind_eq_some_iff.mp found
          exact List.mem_of_find?_eq_some byId
        have small := pskLimits p member (by simpa using notExternal)
        rw [UInt32.toNat_ofNat_of_lt' small]
        exact budget
  · intro _ _ j hj
    exact run.keyUpdate notPending j hj

/-! ## Every labeled step keeps the invariant -/

theorem LocalFlightL.notFailed {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect} {obs : List Obs}
    (flight : LocalFlightL w k cfg c messages d effects obs) : d.failed = c.failed := by
  induction flight with
  | last c m phase _ _ _ _ => exact commit_failed ..
  | more c d m rest phase effects obs _ _ _ _ _ _ ih => rw [ih, commit_failed]


/-- RFC 8446 section 4.6.1: after a clock tick every ticket still cached is
at most seven days old. -/
theorem Agree.tick {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {tr : List Tls.RuntimeStep} (agree : Agree w k cfg c tr) (d : State) (v : SameView c d)
    (secrets : secretsOf d = secretsOf c)
    (kept : ∀ p ∈ d.tickets, p ∈ c.tickets ∧ d.nowMs - p.issuedAt ≤ 604800 * 1000) :
    Agree w k cfg d (pushAll (secretsOf d) tr (tickObs d)) := by
  unfold tickObs
  cases hf : c.failed
  · exact Agree.pushTickets _ _ _ (agree.otherFields v hf) (no_fails_of_running agree hf)
      (fun p m => (kept p m).2)
  · obtain ⟨none_, tickets, closedR, closedW⟩ := agree.erased hf
    have empty : d.tickets = [] := by
      cases h : d.tickets with
      | nil => rfl
      | cons p rest =>
        have := (kept p (by rw [h]; exact List.mem_cons_self)).1
        rw [tickets] at this
        cases this
    rw [empty, List.map_nil, pushAll_nil]
    exact agree.sameView v (fun _ => ⟨secrets.trans none_, empty, v.readClosed.trans closedR,
      v.writeClosed.trans closedW⟩)

theorem StepL.agree {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {input : Input}
    {effects : List Effect} {obs : List Obs} (step : StepL w k cfg c input d effects obs)
    {tr : List Tls.RuntimeStep} (agree : Agree w k cfg c tr) (supported : Supported w k cfg)
    (pskLimits : PskLimits cfg) :
    Agree w k cfg d (pushAll (secretsOf d) tr obs) := by
  have ext : CodecExtensions w := supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  cases step with
  | receive d wire r effects obs running reading reads _ received =>
    exact received.agree agree running reading reads ext (received.failedSecrets running)
  | malformedRecord d wire alert effects obs running _ _ decoded abort =>
    exact abort.agreeAt agree running (decodeRecord_code decoded) (failed_secrets_of_abort abort)
  | ignored => exact agree
  | send sent m phase effects running open_ _ order checked sender _ chunks _ _ _ _ emit =>
    refine emit.preserve (fun s => Agree w k cfg s (pushAll (secretsOf s) tr _)) (fun _ l h => h.held l) ?_
    have a := agree.commit running ext order checked (fun _ => ⟨sender, open_⟩)
      (fun h => absurd rfl h) (secretsOf (commitMessage w k cfg sent cfg.side m phase))
    refine a.sameView (commit_sameView cfg.side m phase chunks.same) (fun f => ?_)
    rw [commit_failed, (chunks.sameView).failed, running] at f
    cases f
  | sendFlight planned sent messages wireEffects semanticEffects obs running open_ _ flight _ _ _ _ _
      emit =>
    refine emit.preserve (fun s => Agree w k cfg s (pushAll (secretsOf s) tr _)) (fun _ l h => h.held l) ?_
    have a := flight.agree (snap := secretsOf (sentFlight c planned sent)) agree running open_ ext
    have v : SameView planned (sentFlight c planned sent) :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine a.sameView v (fun f => ?_)
    rw [v.failed, flight.notFailed, running] at f
    cases f
  | abortNegotiation d a effects obs running allowed abort =>
    exact abort.agreeAt agree running (localAbort_code allowed) (failed_secrets_of_abort abort)
  | invalidSelectedBinder d sh effects obs running _ _ _ _ _ _ _ _ abort
  | invalidSelectedBinderFlight d sh effects obs running _ _ _ _ _ _ _ _ abort =>
    exact abort.agreeAt agree running (by decide) (failed_secrets_of_abort abort)
  | share group running _ _ =>
    exact agree.otherFields ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩ running
  | application d bytes wire running open_ _ allowed sent =>
    have v := sent.sameView
    refine agree.sendData running bytes (secretsOf d) v.run (by rw [v.failed]; exact running)
      v.writeClosed (fun h => by rw [v.readClosed, v.readCanceled]; exact h)
      (fun early limit _ old => agree.appWire running open_ allowed bytes.length early limit old)
      (fun notFinished => ?_) (fun h => ?_)
    · exfalso
      unfold appAllowed at allowed
      simp only [ite_true] at allowed
      unfold TlsEngine.localFinished at notFinished
      split at notFinished <;> simp_all
    · rw [v.earlySent]
      rw [v.hello] at h
      exact (agree.running running).earlyNone h
  | earlyApplication d bytes wire running open_ _ allowed budget sent =>
    have v := sent.sameView
    have allowed' := allowed
    unfold earlyAllowed at allowed'
    simp only [ite_true] at allowed'
    obtain ⟨client, offered, _, _, _, _⟩ := allowed'
    refine agree.sendData running bytes _ ⟨v.firstHello, v.hello, v.retry, v.phase, v.earlyOffered,
      v.serverFinished, v.clientFinished, v.earlyAccepted, v.initialRequest, v.earlyEnded,
      v.updatePending, v.ticketNonces⟩ (by rw [v.failed]; exact running) v.writeClosed
      (fun h => by rw [v.readClosed, v.readCanceled]; exact h)
      (fun early limit compat old =>
        agree.earlyWire running supported pskLimits open_ allowed bytes budget _ early limit compat old)
      (fun _ => rfl) ?_
    intro h
    exfalso
    rcases h with server | none_
    · rw [client] at server; cases server
    · obtain ⟨ch, hello, _⟩ := (agree.running running).earlyOffered offered
      have : d.hello = some ch := v.hello.trans hello
      simp only at none_
      rw [this] at none_
      cases none_
  | ccs => exact agree
  | close d wire running open_ sent =>
    have v := sent.sameView
    have noFail := no_fails_of_running agree running
    have alertSent := agree.sendClosure running open_ ⟨1, 0⟩ (Or.inl rfl)
      ⟨by decide, Or.inl rfl⟩ (secretsOf { d with writeClosed := true })
      (d := { d with writeClosed := true })
      ⟨v.firstHello, v.hello, v.retry, v.phase, v.earlyOffered, v.serverFinished, v.clientFinished,
        v.earlyAccepted, v.initialRequest, v.earlyEnded, v.updatePending, v.ticketNonces⟩ v.earlySent
      (by simp only; rw [v.failed]; exact running) v.readClosed v.readCanceled
      (fun _ => rfl) (fun _ => rfl)
    rw [pushAll_cons, pushAll_cons, pushAll_nil]
    refine alertSent.closeAfterNotify _ ⟨⟨.sendAlert ⟨1, 0⟩, secretsOf { d with writeClosed := true }⟩,
      ?_, ⟨1, 0⟩, rfl, rfl⟩ ?_
    · rw [push_single _ _ _ (by intro h; cases h)]; simp [Obs.event]
    · intro y mem
      rw [push_single _ _ _ (by intro h; cases h)] at mem
      rcases members_snoc mem with mem | rfl
      · exact noFail y mem
      · simp [Obs.event, Tls.RuntimeEvent.Fails, Tls.Alert.IsError, Tls.Alert.IsClosure,
          Tls.Alert.closeNotify]
  | cancelClose d wire running open_ _ _ sent =>
    have v := sent.sameView
    have noFail := no_fails_of_running agree running
    have alertSent := agree.sendClosure running open_ ⟨1, 0⟩ (Or.inl rfl)
      ⟨by decide, Or.inl rfl⟩ (secretsOf { d with writeCanceled := true, writeClosed := true })
      (d := { d with writeCanceled := true, writeClosed := true })
      ⟨v.firstHello, v.hello, v.retry, v.phase, v.earlyOffered, v.serverFinished, v.clientFinished,
        v.earlyAccepted, v.initialRequest, v.earlyEnded, v.updatePending, v.ticketNonces⟩ v.earlySent
      (by simp only; rw [v.failed]; exact running) v.readClosed v.readCanceled
      (fun _ => rfl) (fun _ => rfl)
    rw [pushAll_cons, pushAll_cons, pushAll_nil]
    refine alertSent.closeAfterNotify _ ⟨⟨.sendAlert ⟨1, 0⟩,
      secretsOf { d with writeCanceled := true, writeClosed := true }⟩, ?_, ⟨1, 0⟩, rfl, rfl⟩ ?_
    · rw [push_single _ _ _ (by intro h; cases h)]; simp [Obs.event]
    · intro y mem
      rw [push_single _ _ _ (by intro h; cases h)] at mem
      rcases members_snoc mem with mem | rfl
      · exact noFail y mem
      · simp [Obs.event, Tls.RuntimeEvent.Fails, Tls.Alert.IsError, Tls.Alert.IsClosure,
          Tls.Alert.closeNotify]
  | cancel d wire running open_ _ _ sent =>
    have v := sent.sameView
    rw [pushAll_cons, pushAll_nil]
    exact agree.sendClosure running open_ ⟨1, 90⟩ (Or.inr rfl) ⟨by decide, Or.inl rfl⟩ _
      (d := { d with writeCanceled := true })
      ⟨v.firstHello, v.hello, v.retry, v.phase, v.earlyOffered, v.serverFinished, v.clientFinished,
        v.earlyAccepted, v.initialRequest, v.earlyEnded, v.updatePending, v.ticketNonces⟩ v.earlySent
      (by simp only; rw [v.failed]; exact running) v.readClosed v.readCanceled
      (fun h => absurd h (by decide)) (fun h => by simp only; rw [v.writeClosed]; exact h)
  | cleanEnd => exact agree
  | truncatedEnd _ running =>
    rw [secretsOf_erase]
    exact agree.terminate running
  | transportFailure =>
    rw [secretsOf_erase]
    cases hf : c.failed
    · simp only [Bool.false_eq_true, ite_false]
      exact agree.terminate hf
    · simp only [ite_true]
      exact Agree.erase c agree.facts
  | internalFailure d effects obs running abort =>
    exact abort.agreeAt agree running (by decide) (failed_secrets_of_abort abort)
  | tick elapsed =>
    exact agree.tick _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩ rfl (fun p mem => by
        obtain ⟨old, within⟩ := List.mem_filter.mp mem
        simp only [decide_eq_true_eq] at within
        refine ⟨old, ?_⟩
        have := Nat.min_le_right p.lifetime 604800
        have := Nat.mul_le_mul_right 1000 this
        simp only
        omega)
  | exporter => exact agree
  | earlyExporter => exact agree
  | flush => exact agree.held _

end

end TlsEngine
