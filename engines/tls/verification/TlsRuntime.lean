import TlsInvariant
import TlsTraceSnoc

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
  | serverName (name : Option Bytes)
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
      c.writeClosed = false →
      SendRecord w k cfg { c with outgoingFragment := [] } 21
        (Tls.alertG.enc ⟨2, a⟩) d wire →
      AbortL w k cfg c a (erase c) [.wire wire, .log a, .failed a, .closeWrite]
        [.fatal, .sendAlert ⟨2, a⟩, .closeWrite]
  | closed (c : State) (a : UInt8) :
      c.writeClosed = true → AbortL w k cfg c a (erase c) [.log a, .failed a] [.fatal]
  | exhausted (c : State) (a : UInt8) :
      (recordTraffic cfg c 21).epoch ≠ .plaintext →
      ((recordTraffic cfg c 21).sequence ≥ 2 ^ 64 ∨
       ∀ info, k.suite (trafficSuite c (recordTraffic cfg c 21)) = some info →
         (recordTraffic cfg c 21).sequence ≥ info.recordLimit) →
      AbortL w k cfg c a (erase c) [.log a, .failed a, .closeWrite] [.fatal, .closeWrite]

inductive ConsumeL (w : Codec) (k : Crypto) (cfg : Config) :
    State → Bytes → State → List Effect → List Obs → Prop where
  | empty (c : State) : ConsumeL w k cfg c [] { c with incomingFragment := [] } [] []
  | prefix (c : State) (bytes : Bytes) :
      bytes ≠ [] → w.decode bytes = .incomplete →
      ConsumeL w k cfg c bytes
        { c with incomingFragment := bytes, incomingEpoch := (readTraffic cfg c).epoch } [] []
  | message (c d e : State) (bytes rest : Bytes) (m : Body) (first tail : List Effect)
      (obs : List Obs) :
      w.decode bytes = .message m rest →
      ReceiveHandshake w k cfg c m rest d first → ConsumeL w k cfg d rest e tail obs →
      ConsumeL w k cfg c bytes e (first ++ tail) (committedObs w cfg c cfg.side.peer m ++ obs)
  | malformed (c d : State) (bytes : Bytes) (effects : List Effect) (obs : List Obs) :
      w.decode bytes = .malformed → AbortL w k cfg c 50 d effects obs →
      ConsumeL w k cfg c bytes d effects obs
  | unknown (c d : State) (bytes : Bytes) (effects : List Effect) (obs : List Obs) :
      w.decode bytes = .unexpected → AbortL w k cfg c 10 d effects obs →
      ConsumeL w k cfg c bytes d effects obs
  | rejected (c d : State) (bytes rest : Bytes) (m : Body) (a : UInt8)
      (effects : List Effect) (obs : List Obs) :
      w.decode bytes = .message m rest →
      fault (handshakeChecks w k cfg c cfg.side.peer m) = some a →
      AbortL w k cfg c a d effects obs → ConsumeL w k cfg c bytes d effects obs
  | boundary (c d : State) (bytes rest : Bytes) (m : Body) (effects : List Effect)
      (obs : List Obs) :
      w.decode bytes = .message m rest → boundaryMessage m = true → rest ≠ [] →
      AbortL w k cfg c 10 d effects obs → ConsumeL w k cfg c bytes d effects obs
  | optional (c d : State) (bytes rest : Bytes) (m : Body) (a : UInt8)
      (effects : List Effect) (obs : List Obs) :
      w.decode bytes = .message m rest → OptionalPeerFault w k cfg c m a →
      AbortL w k cfg c a d effects obs → ConsumeL w k cfg c bytes d effects obs

inductive DeliverL (w : Codec) (k : Crypto) (cfg : Config) :
    State → UInt8 → Bytes → State → List Effect → List Obs → Prop where
  | handshake (c d : State) (bytes : Bytes) (effects : List Effect) (obs : List Obs) :
      c.readCanceled = false → Good (contentChecks w cfg c 22 bytes) →
      ConsumeL w k cfg c (c.incomingFragment ++ bytes) d effects obs →
      DeliverL w k cfg c 22 bytes d effects obs
  | application (c : State) (bytes : Bytes) :
      Good (contentChecks w cfg c 23 bytes) → c.readCanceled = false →
      DeliverL w k cfg c 23 bytes
        { c with earlyReceived := if earlyAllowed cfg c false then c.earlyReceived + bytes.length else c.earlyReceived }
        [.application bytes (decide (earlyAllowed cfg c false))] [.receiveData]
  | canceledData (c : State) (kind : UInt8) (bytes : Bytes) :
      c.readCanceled = true → kind ≠ 21 → DeliverL w k cfg c kind bytes c [] []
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
      alertFallback w k cfg c r = none →
      AbortL w k cfg c 20 d effects obs → ReceiveRecordL w k cfg c r d effects obs
  | handshakeAlert (c d : State) (r : TLSPlaintext) (info : SuiteInfo)
      (clear content : Bytes) (effects : List Effect) (obs : List Obs) :
      Good (recordChecks cfg c r) → r.ctype = 23 → k.suite c.suite = some info →
      k.aeadOpen c.suite (keyBytes w k c (readTraffic cfg c) info)
        (nonce w k c (readTraffic cfg c) info)
        (w.header r.ctype r.legacyRecordVersion r.fragment.length) r.fragment = none →
      alertFallback w k cfg c r = some clear → clear.length ≤ 16385 →
      splitInner clear = some (21, content) →
      DeliverL w k cfg { c with read := bump c.read } 21 content d effects obs →
      ReceiveRecordL w k cfg c r d effects obs
  | badHandshakeAlert (c d : State) (r : TLSPlaintext) (info : SuiteInfo)
      (clear : Bytes) (a : UInt8) (effects : List Effect) (obs : List Obs) :
      Good (recordChecks cfg c r) → r.ctype = 23 → k.suite c.suite = some info →
      k.aeadOpen c.suite (keyBytes w k c (readTraffic cfg c) info)
        (nonce w k c (readTraffic cfg c) info)
        (w.header r.ctype r.legacyRecordVersion r.fragment.length) r.fragment = none →
      alertFallback w k cfg c r = some clear →
      (if clear.length > 16385 then a = 22 else
        (∀ content, splitInner clear ≠ some (21, content)) ∧ a = 10) →
      AbortL w k cfg c a d effects obs → ReceiveRecordL w k cfg c r d effects obs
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
      StepL w k cfg c (.send m) (commitMessage w k cfg sent cfg.side m phase)
        (effects ++ compatibilityEffects w cfg c [m] ++ messageEffects w k cfg c cfg.side m)
        (committedObs w cfg c cfg.side m)
  | sendFlight (c planned sent : State) (messages : List Body)
      (wireEffects semanticEffects : List Effect) (obs : List Obs) :
      c.failed = false → c.writeClosed = false → c.writeCanceled = false →
      LocalFlightL w k cfg c messages planned semanticEffects obs →
      SendChunks w k cfg c (messages.flatMap w.encode) sent wireEffects →
      StepL w k cfg c (.sendFlight messages) (sentFlight c planned sent)
        (wireEffects ++ compatibilityEffects w cfg c messages ++ semanticEffects) obs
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
  | share (c : State) (group : UInt16) :
      c.failed = false → c.phase = .start ∨ c.phase = .retryHello ∨ c.phase = .answerHello →
      group ∈ cfg.groups →
      StepL w k cfg c (.prepareShare group)
        { c with localShares := c.localShares.filter (fun p => p.1 != group) ++ [(group, k.privateKey group (k.fresh c.randomCounter 64))], randomCounter := c.randomCounter + 1 } [] []
  | application (c d : State) (bytes wire : Bytes) :
      c.failed = false → c.writeClosed = false → c.writeCanceled = false →
      appAllowed cfg c true → SendRecord w k cfg c 23 bytes d wire →
      StepL w k cfg c (.application bytes) d [.wire wire] [.sendData bytes]
  | earlyApplication (c d : State) (bytes wire : Bytes) :
      c.failed = false → c.writeClosed = false → c.writeCanceled = false →
      earlyAllowed cfg c true → c.earlySent + bytes.length ≤ earlyLimit w cfg c →
      SendRecord w k cfg c 23 bytes d wire →
      StepL w k cfg c (.earlyApplication bytes)
        { d with earlySent := c.earlySent + bytes.length } [.wire wire] [.sendData bytes]
  | ccs (c : State) :
      c.failed = false → c.writeClosed = false → c.firstHello.isSome ∧ localFinished cfg c = false →
      StepL w k cfg c .changeCipherSpec c [.wire (w.recordBytes ⟨20, 0x0303, [1]⟩)] []
  | close (c d : State) (wire : Bytes) :
      c.failed = false → c.writeClosed = false →
      SendRecord w k cfg c 21 (Tls.alertG.enc ⟨1, 0⟩) d wire →
      StepL w k cfg c .close { d with writeClosed := true, outgoingFragment := [] }
        [.wire wire, .closeWrite] [.sendAlert ⟨1, 0⟩, .closeWrite]
  | cancel (c d : State) (wire : Bytes) :
      c.failed = false → c.writeClosed = false →
      SendRecord w k cfg c 21 (Tls.alertG.enc ⟨1, 90⟩) d wire →
      StepL w k cfg c .cancel { d with writeCanceled := true } [.wire wire] [.sendAlert ⟨1, 90⟩]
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
      StepL w k cfg c (.tick elapsed)
        { c with nowMs := c.nowMs + elapsed, tickets := c.tickets.filter fun p =>
          c.nowMs + elapsed - p.issuedAt ≤ min p.lifetime 604800 * 1000 ∧
          c.nowMs + elapsed - p.authenticationAt ≤ cfg.ticketMaterialLifetime } []
        (tickObs { c with nowMs := c.nowMs + elapsed, tickets := c.tickets.filter fun p =>
          c.nowMs + elapsed - p.issuedAt ≤ min p.lifetime 604800 * 1000 ∧
          c.nowMs + elapsed - p.authenticationAt ≤ cfg.ticketMaterialLifetime })
  | exporter (c : State) (label : Bytes) (context : Option Bytes) (length : Nat) :
      c.failed = false → c.clientFinished = true → 0 < label.length → label.length + 6 ≤ 255 →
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

/-! ## The labels add no behavior and miss none -/

section Labels

set_option linter.unusedTactic false

variable {w : Codec} {k : Crypto} {cfg : Config}

theorem AbortL.abort {c d : State} {a : UInt8} {effects : List Effect} {obs : List Obs}
    (h : AbortL w k cfg c a d effects obs) : Abort w k cfg c a d effects := by
  cases h <;> first
    | (apply Abort.alert <;> assumption)
    | (apply Abort.closed <;> assumption)
    | (apply Abort.exhausted <;> assumption)

theorem Abort.label {c d : State} {a : UInt8} {effects : List Effect}
    (h : Abort w k cfg c a d effects) : ∃ obs, AbortL w k cfg c a d effects obs := by
  cases h <;> apply Exists.intro <;> first
    | (apply AbortL.alert <;> assumption)
    | (apply AbortL.closed <;> assumption)
    | (apply AbortL.exhausted <;> assumption)

/-- Close the premises of a constructor from hypotheses, forgetting labels. -/
local macro "premises" : tactic => `(tactic| first
  | assumption
  | exact AbortL.abort ‹_›)

theorem ConsumeL.consume {c d : State} {bytes : Bytes} {effects : List Effect} {obs : List Obs}
    (h : ConsumeL w k cfg c bytes d effects obs) : Consume w k cfg c bytes d effects := by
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
    (h : Consume w k cfg c bytes d effects) : ∃ obs, ConsumeL w k cfg c bytes d effects obs := by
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
    | (apply ReceiveRecord.handshakeAlert <;> first | assumption | exact DeliverL.deliver ‹_›)
    | (apply ReceiveRecord.badHandshakeAlert <;> premises)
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
  case handshakeAlert =>
    rename_i delivered
    obtain ⟨_, delivered⟩ := delivered.label
    apply Exists.intro; (apply ReceiveRecordL.handshakeAlert <;> assumption)
  all_goals
    rename_i abort
    obtain ⟨_, abort⟩ := abort.label
    apply Exists.intro
    first
    | (apply ReceiveRecordL.badHeader <;> assumption)
    | (apply ReceiveRecordL.badMac <;> assumption)
    | (apply ReceiveRecordL.badHandshakeAlert <;> assumption)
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
    | (apply Step.share <;> assumption)
    | (apply Step.application <;> assumption)
    | (apply Step.earlyApplication <;> assumption)
    | (apply Step.ccs <;> assumption)
    | (apply Step.close <;> assumption)
    | (apply Step.cancel <;> assumption)
    | (apply Step.cleanEnd <;> assumption)
    | (apply Step.truncatedEnd <;> assumption)
    | exact Step.transportFailure _
    | (apply Step.internalFailure <;> premises)
    | exact Step.tick _ _
    | (apply Step.exporter <;> assumption)
    | (apply Step.earlyExporter <;> assumption)

theorem Step.label {c d : State} {input : Input} {effects : List Effect}
    (h : Step w k cfg c input d effects) : ∃ obs, StepL w k cfg c input d effects obs := by
  cases h
  case receive =>
    rename_i received
    obtain ⟨_, received⟩ := received.label
    apply Exists.intro; (apply StepL.receive <;> assumption)
  case sendFlight =>
    rename_i flight _
    obtain ⟨_, flight⟩ := flight.label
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
  case internalFailure =>
    rename_i abort
    obtain ⟨_, abort⟩ := abort.label
    apply Exists.intro; (apply StepL.internalFailure <;> assumption)
  case transportFailure => exact ⟨_, StepL.transportFailure _⟩
  case tick => exact ⟨_, StepL.tick _ _⟩
  all_goals apply Exists.intro
  all_goals first
    | (apply StepL.ignored <;> assumption)
    | (apply StepL.send <;> assumption)
    | (apply StepL.share <;> assumption)
    | (apply StepL.application <;> assumption)
    | (apply StepL.earlyApplication <;> assumption)
    | (apply StepL.ccs <;> assumption)
    | (apply StepL.close <;> assumption)
    | (apply StepL.cancel <;> assumption)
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
  | .serverName name => .reportServerName name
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

/-- RFC 8446 section 4.2.10: what a client's first ClientHello promises
about its early data, from `SentHello`. -/
def EarlyOffer (w : Codec) (k : Crypto) (cfg : Config) (ch : ClientHello) : Prop :=
  (∀ s ∈ ch.cipherSuites, s ∈ cfg.suites) ∧
  (Has ch.exts 42 → ∃ o p, ExtIs w ch.exts 41 (.offeredPsks o) ∧
    o.identities.head?.map Tls.PskIdentity.identity = some p.identity ∧
    pskByIdentity cfg p.identity = some p ∧
    0 < p.earlyLimit ∧ p.suite ∈ ch.cipherSuites ∧
    (k.suite p.suite).map SuiteInfo.hash = some p.hash)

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
  clientStart : c.phase = .clientStart → c.serverFinished = true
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
      helloDecodes := fun _ h => by cases h
      firstOffer := fun _ h => by cases h
      earlyOffered := fun h => by cases h
      ownFinished := fun h => by simp [TlsEngine.localFinished] at h
      clientFinished := fun h => by cases h
      serverFinished := fun h => by cases h
      clientAfterServer := fun h => by cases h
      clientStart := fun h => by cases h
      connected := fun h => by cases h
      earlyAccepted := fun _ h => by cases h
      requests := fun _ _ => rfl
      earlyEnded := fun _ h => by simp [hist, Tls.runtimeHistory] at h
      earlyBytes := fun _ => rfl
      earlyNone := fun _ => rfl
      keyUpdate := fun _ _ h => by simp [wireOfTrace, Tls.runtimeWireEvents] at h }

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

end

end TlsEngine
