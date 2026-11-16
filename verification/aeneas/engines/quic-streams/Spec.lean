module
public import Mathlib.Tactic
@[expose] public section

namespace QuicStreamSpec

open scoped Classical

variable {id : Nat}

/-- RFC 9000 sections 2.1 and 19.8: exclusive bound on offsets and identifiers. -/
def bound : Nat := 2 ^ 62

/-- RFC 9000 sections 4.6 and 19.11: inclusive bound on stream counts. -/
def streamBound : Nat := 2 ^ 60

/-- RFC 9000 section 3.1, Figure 2. Disabled is an absent unidirectional half. -/
inductive SendState where
  | disabled | ready | send | dataSent | dataReceived | resetSent | resetReceived
  deriving DecidableEq

/-- RFC 9000 section 3.2, Figure 3. Disabled is an absent unidirectional half. -/
inductive ReceiveState where
  | disabled | receive | sizeKnown | dataReceived | dataRead | resetReceived | resetRead
  deriving DecidableEq

/-- RFC 9000 sections 3.1 and 3.3: no sender frames after either terminal state. -/
def SendTerminal (s : SendState) : Prop :=
  s = .disabled ∨ s = .dataReceived ∨ s = .resetReceived

/-- RFC 9000 sections 3.2 and 3.4: application consumption completes reception. -/
def ReceiveTerminal (s : ReceiveState) : Prop :=
  s = .disabled ∨ s = .dataRead ∨ s = .resetRead

/-- RFC 9000 section 3.1: notifications name the engine's send signals;
blocked also opens the sender, and retransmission does not reopen it. -/
inductive SendMessage where
  | data | blocked | finish | acknowledge | reset | acknowledgeReset | retransmit
  deriving DecidableEq

/-- RFC 9000 sections 3.1 and 3.3: all sender edges, including retransmission.
Acknowledgement here means acknowledgement of ALL data and FIN, not one packet. -/
inductive SendStep : SendState → SendMessage → SendState → Prop where
  | data (h : s = .ready ∨ s = .send) : SendStep s .data .send
  | blocked (h : s = .ready ∨ s = .send) : SendStep s .blocked .send
  | finish (h : s = .ready ∨ s = .send) : SendStep s .finish .dataSent
  | acknowledge : SendStep .dataSent .acknowledge .dataReceived
  | reset (h : s = .ready ∨ s = .send ∨ s = .dataSent) : SendStep s .reset .resetSent
  | retransmit (h : s = .send ∨ s = .dataSent) : SendStep s .retransmit s
  | retransmitReset : SendStep .resetSent .reset .resetSent
  | acknowledgeReset : SendStep .resetSent .acknowledgeReset .resetReceived

/-- RFC 9000 section 3.2: notifications name the engine's receive signals. -/
inductive ReceiveMessage where
  | data | fin | complete | read | reset | readReset
  deriving DecidableEq

/-- RFC 9000 section 3.2: all receiver edges. The two optional edges of Figure 3
are included. Late frames are handled separately without reopening terminal halves. -/
inductive ReceiveStep : ReceiveState → ReceiveMessage → ReceiveState → Prop where
  | data (h : s = .receive ∨ s = .sizeKnown) : ReceiveStep s .data s
  | fin : ReceiveStep .receive .fin .sizeKnown
  | complete : ReceiveStep .sizeKnown .complete .dataReceived
  | read : ReceiveStep .dataReceived .read .dataRead
  | reset (h : s = .receive ∨ s = .sizeKnown ∨ s = .dataReceived) :
      ReceiveStep s .reset .resetReceived
  | suppressReset : ReceiveStep .dataReceived .reset .dataReceived
  | completeAfterReset : ReceiveStep .resetReceived .complete .dataReceived
  | readReset : ReceiveStep .resetReceived .readReset .resetRead

/-- RFC 9000 sections 4.1, 4.5, 4.6 and 19.4 through 19.14:
transport errors used by this engine. Encoding is FRAME_ENCODING_ERROR. -/
inductive Error where
  | encoding | flowControl | streamLimit | streamState | finalSize
  deriving DecidableEq

/-- RFC 9000 sections 19.4, 19.5, 19.8 through 19.14 and 19.19.
These are decoded frames: optional offsets and lengths have already been resolved.
The length is the payload list length; packet framing belongs to the lower layer. -/
inductive Frame where
  | stream (id offset : Nat) (bytes : List UInt8) (fin : Bool)
  | resetStream (id error finalSize : Nat)
  | stopSending (id error : Nat)
  | maxData (maximum : Nat)
  | maxStreamData (id maximum : Nat)
  | maxStreams (unidirectional : Bool) (maximum : Nat)
  | dataBlocked (maximum : Nat)
  | streamDataBlocked (id maximum : Nat)
  | streamsBlocked (unidirectional : Bool) (maximum : Nat)
  | close (application : Bool) (error : Nat)
  deriving DecidableEq

/-- RFC 9000 section 2.4: the application observations provided by the engine. -/
inductive Event where
  | opened (id : Nat) (isLocal : Bool)
  | writable (id more : Nat)
  | data (id offset : Nat) (bytes : List UInt8)
  | «end» (id : Nat)
  | reset (id : Nat) (sending : Bool) (error : Nat)
  | closed (id : Nat)
  | blocked (unidirectional : Bool)
  | connectionClosed (error : Option Error)
  deriving DecidableEq

/-- RFC 9000 sections 2.4 and 3: wire sends and application deliveries are distinct. -/
inductive Effect where
  | wire (frame : Frame)
  | deliver (event : Event)
  deriving DecidableEq

/-- RFC 9000 sections 2.2, 3 and 4.5: offsets are absolute, byte histories persist,
and sparse acknowledgement is distinct from the highest offset sent.
Reservations and read credit describe the engine's application interface. -/
structure Stream where
  id : Nat
  send : SendState
  receive : ReceiveState
  sendBytes : List UInt8
  emitted : Nat
  sent : Nat → Prop
  acknowledged : Nat → Prop
  sendFinal : Option Nat
  finAcknowledged : Bool
  writeCredit : Nat
  peerLimit : Nat
  receiveBytes : Nat → Option UInt8
  high : Nat
  finalSize : Option Nat
  read : Nat
  readCredit : Nat
  receiveLimit : Nat
  stopped : Bool
  sendError : Nat
  receiveError : Nat

/-- RFC 9000 sections 2.1, 3.4, 4.1 and 4.6: closed streams retain accounting;
the four next-name counters are cumulative, never counts of live streams.
Validated transport parameters supply the initial limits. -/
structure Machine where
  server : Bool
  streams : List Stream
  nextNames : Nat → Nat
  nameLimit : Nat → Nat
  initialPeerLimit : Nat → Nat
  initialReceiveLimit : Nat → Nat
  peerMaxData : Nat
  receiveMaxData : Nat
  closed : Bool

/-- RFC 9000 section 2.1: the initiator bit is relative to the local endpoint. -/
def Local (s : Machine) (id : Nat) : Bool := (id % 2 == 1) == s.server

/-- RFC 9000 sections 2.1 and 3: initial halves depend on direction and initiator. -/
def initial (m : Machine) (id : Nat) : Stream :=
  { id, send := if id % 4 ≥ 2 ∧ !Local m id then .disabled else .ready,
    receive := if id % 4 ≥ 2 ∧ Local m id then .disabled else .receive,
    sendBytes := [], emitted := 0, sent := fun _ => False,
    acknowledged := fun _ => False, sendFinal := none, finAcknowledged := false,
    writeCredit := 0, peerLimit := m.initialPeerLimit (id % 4),
    receiveBytes := fun _ => none, high := 0, finalSize := none,
    read := 0, readCredit := 0, receiveLimit := m.initialReceiveLimit (id % 4),
    stopped := false, sendError := 0, receiveError := 0 }

/-- RFC 9000 sections 2.1 and 3.2: opening a name creates every preceding missing
name of the same type. The returned names are in creation order. -/
def openThrough (m : Machine) (id : Nat) : Machine × List Stream :=
  let kind := id % 4
  let start := m.nextNames kind
  let count := id / 4 + 1 - start
  let created := (List.range count).map (fun n => initial m (4 * (start + n) + kind))
  ({ m with streams := m.streams ++ created,
            nextNames := fun k => if k = kind then max start (id / 4 + 1) else m.nextNames k },
    created)

/-- RFC 9000 sections 19.4, 19.5, 19.8, 19.10 and 19.13: direction, existence,
and peer stream limits are checked before any per-stream processing. -/
def prepare (m : Machine) (id : Nat) (sending : Bool) : Except Error (Machine × Stream) :=
  if id ≥ bound then .error .encoding
  else if id % 4 ≥ 2 ∧ Local m id ≠ sending then .error .streamState
  else match m.streams.find? (fun s => s.id == id) with
  | some s => .ok (m, s)
  | none =>
      if Local m id then .error .streamState
      else if id / 4 ≥ m.nameLimit (id % 4) then .error .streamLimit
      else .ok ((openThrough m id).1, initial m id)

/-- RFC 9000 sections 4.1, 4.4 and 19.9: highest offsets, not payload lengths,
are summed. Retired streams stay in this sum. -/
def received (m : Machine) : Nat := (m.streams.map (·.high)).sum

/-- RFC 9000 sections 4.1 and 19.9: retransmissions consume no new credit. -/
def emitted (m : Machine) : Nat := (m.streams.map (·.emitted)).sum

/-- RFC 9000 sections 2.4 and 4.1: reservations share connection credit. -/
def claimed (m : Machine) : Nat :=
  (m.streams.map (fun s => s.sendBytes.length + s.writeCredit)).sum

/-- RFC 9000 sections 2.1 and 4.6: stream IDs are unique and bounded, all lower
names exist, and each type's cumulative count stays within its advertised limit. -/
def Names (m : Machine) : Prop :=
  (m.streams.map (·.id)).Nodup ∧
  (∀ s ∈ m.streams, s.id < bound ∧ s.id / 4 < m.nextNames (s.id % 4)) ∧
  (∀ kind, kind < 4 → m.nextNames kind ≤ m.nameLimit kind ∧ m.nameLimit kind ≤ streamBound) ∧
  (∀ kind n, kind < 4 → n < m.nextNames kind →
    ∃ s ∈ m.streams, s.id = 4 * n + kind)

/-- RFC 9000 sections 2.2, 4.1 and 4.5: stream and connection safety invariants.
The final size charges even gaps in the byte history, including after reset. -/
def FlowControl (m : Machine) : Prop :=
  emitted m ≤ m.peerMaxData ∧ claimed m ≤ m.peerMaxData ∧ received m ≤ m.receiveMaxData ∧
  ∀ s ∈ m.streams,
    s.emitted ≤ s.sendBytes.length ∧ s.sendBytes.length + s.writeCredit ≤ s.peerLimit ∧
    s.peerLimit < bound ∧ s.read ≤ s.high ∧ s.high ≤ s.receiveLimit ∧ s.receiveLimit < bound ∧
    (∀ size, s.finalSize = some size → s.high = size) ∧
    (∀ i, s.acknowledged i → s.sent i) ∧ (∀ i, s.sent i → i < s.emitted)

/-- RFC 9000 sections 2.1 and 4.4: replacing one stream cannot retire another. -/
def replace (m : Machine) (s : Stream) : Machine :=
  { m with streams := m.streams.map (fun old => if old.id = s.id then s else old) }

/-- RFC 9000 sections 2.2 and 4.5: consistency of a STREAM range with final size. -/
def ConsistentSize (s : Stream) (endOffset : Nat) (fin : Bool) : Prop :=
  (∀ size, s.finalSize = some size → endOffset ≤ size ∧ (fin = true → endOffset = size)) ∧
  (fin = true → s.high ≤ endOffset)

/-- RFC 9000 sections 2.2 and 3.2: a byte is received once; duplicates are discarded.
Conflicting retransmissions need not cause an error at this receiver. -/
def insertBytes (old : Nat → Option UInt8) (offset : Nat) (bytes : List UInt8)
    (i : Nat) : Option UInt8 :=
  match old i with
  | some b => some b
  | none => if offset ≤ i then bytes[i - offset]? else none

/-- RFC 9000 section 3.2: coverage means every offset below the final size,
not just seeing the largest offset or receiving the same byte several times. -/
def Complete (bytes : Nat → Option UInt8) (size : Nat) : Prop :=
  ∀ i, i < size → ∃ b, bytes i = some b

/-- RFC 9000 section 3.2: the engine chooses to discard data after reset;
the optional recovery-to-Data-Recvd edge is specified by ReceiveStep above. -/
noncomputable def receiveData (s : Stream) (offset : Nat) (bytes : List UInt8)
    (fin : Bool) : Except Error Stream := by
  classical
  exact
    if offset + bytes.length ≥ bound then .error .encoding
    else if ¬ ConsistentSize s (offset + bytes.length) fin then .error .finalSize
    else if offset + bytes.length > s.receiveLimit then .error .flowControl
    else
      let high := max s.high (offset + bytes.length)
      let finalSize := if fin then some (offset + bytes.length) else s.finalSize
      let active := s.receive = .receive ∨ s.receive = .sizeKnown
      let data := if active ∨ s.receive = .dataReceived then
                    insertBytes s.receiveBytes offset bytes else s.receiveBytes
      let phase := if active then
        match finalSize with
        | none => ReceiveState.receive
        | some size => if Complete data size then .dataReceived else .sizeKnown
        else s.receive
      .ok { s with receive := phase, high, finalSize, receiveBytes := data }

/-- RFC 9000 sections 3.2, 4.4 and 4.5: reset fixes the final size and discards
unread bytes; already consumed terminal streams do not reopen. -/
noncomputable def receiveReset (s : Stream) (error size : Nat) : Except Error Stream := by
  classical
  exact
    if size ≥ bound ∨ error ≥ bound then .error .encoding
    else if ¬ ConsistentSize s size true then .error .finalSize
    else if size > s.receiveLimit then .error .flowControl
    else .ok { s with
      high := size, finalSize := some size,
      receive := if s.receive = .receive ∨ s.receive = .sizeKnown ∨ s.receive = .dataReceived
                 then .resetReceived else s.receive,
      receiveError := if s.receive = .resetReceived ∨ s.receive = .resetRead then s.receiveError else error }

/-- RFC 9000 sections 3.1 and 3.5: immediate reset is the engine's permitted
choice in Data Sent; the other direction and its credit remain untouched. -/
def resetSend (s : Stream) (error : Nat) : Stream :=
  { s with
    send := .resetSent, sendFinal := some (if s.send = .dataSent then s.sendFinal.getD s.emitted else s.emitted),
    writeCredit := 0, sendError := error }

/-- RFC 9000 sections 3.1, 3.3 and 19.4: RESET_STREAM is retransmitted until ACK. -/
def resetFrame (s : Stream) : Frame := .resetStream s.id s.sendError (s.sendFinal.getD s.emitted)

/-- RFC 9000 sections 4.1, 4.5 and 19.9: a valid local stream update must also
fit the connection window; credit is checked even after STOP_SENDING or reset. -/
def accept (m : Machine) (s : Stream) : Except Error Machine :=
  let next := replace m s
  if received next ≤ m.receiveMaxData then .ok next else .error .flowControl

/-- RFC 9000 sections 2.1 and 3.2: implicit creation is observable for each name. -/
def opened (old next : Machine) : List Effect :=
  (next.streams.drop old.streams.length).map (fun s => .deliver (.opened s.id false))

/-- RFC 9000 sections 19.4 through 19.14 and 19.19: all authenticated frame
inputs have an outcome. Error checking occurs before effects are released.
MAX values use max, so decreases have no effect. Blocked frames grant no credit. -/
noncomputable def receiveFrame (m : Machine) (f : Frame) : Except Error (Machine × List Effect) := by
  classical
  exact match f with
  | .stream id offset bytes fin => do
      let (p, s) ← prepare m id false
      let t ← receiveData s offset bytes fin
      let next ← accept p t
      pure (next, opened m p)
  | .resetStream id error size => do
      let (p, s) ← prepare m id false
      let t ← receiveReset s error size
      let next ← accept p t
      pure (next, opened m p)
  | .stopSending id error => do
      if error ≥ bound then throw .encoding
      let (p, s) ← prepare m id true
      if s.send = .ready ∨ s.send = .send ∨ s.send = .dataSent then
        let t := resetSend s error
        pure (replace p t, opened m p ++ [.wire (resetFrame t), .deliver (.reset id true error)])
      else pure (p, opened m p)
  | .maxStreamData id maximum => do
      if maximum ≥ bound then throw .encoding
      let (p, s) ← prepare m id true
      pure (replace p { s with peerLimit := max s.peerLimit maximum }, opened m p)
  | .streamDataBlocked id maximum => do
      if maximum ≥ bound then throw .encoding
      let (p, _) ← prepare m id false
      pure (p, opened m p)
  | .maxData maximum =>
      if maximum ≥ bound then .error .encoding
      else .ok ({ m with peerMaxData := max m.peerMaxData maximum }, [])
  | .maxStreams uni maximum =>
      if maximum > streamBound then .error .encoding
      else .ok ({ m with nameLimit := (fun k =>
        if ((k ≥ 2) ↔ uni = true) ∧ (k % 2 == 1) = m.server
        then max (m.nameLimit k) maximum else m.nameLimit k) }, [])
  | .dataBlocked maximum =>
      if maximum ≥ bound then .error .encoding else .ok (m, [])
  | .streamsBlocked _ maximum =>
      if maximum > streamBound then .error .encoding else .ok (m, [])
  | .close _ error =>
      if error ≥ bound then .error .encoding
      else .ok ({ m with closed := true }, [.deliver (.connectionClosed none)])

/-- RFC 9000 sections 4.1, 4.6 and 19.19: required errors close the connection
and notify the application. The error tag corresponds to its transport code. -/
def errorCode : Error → Nat
  | .flowControl => 3
  | .streamLimit => 4
  | .streamState => 5
  | .finalSize => 6
  | .encoding => 7

/-- RFC 9000 sections 19.19 and 3.4: no new stream activity after connection close. -/
noncomputable def input (m : Machine) (f : Frame) : Machine × List Effect :=
  if m.closed then (m, []) else
    match receiveFrame m f with
    | .ok result => result
    | .error e => ({ m with closed := true },
        [.wire (.close false (errorCode e)), .deliver (.connectionClosed (some e))])

/-- RFC 9000 section 2.2: outgoing ranges contain only the immutable application
history; FIN always identifies the same final size. -/
def Content (s : Stream) (offset : Nat) (bytes : List UInt8) : Prop :=
  offset + bytes.length ≤ s.sendBytes.length ∧
  ∀ i b, bytes[i]? = some b → s.sendBytes[offset + i]? = some b

/-- RFC 9000 sections 3.1 and 3.3: frame permissions depend on the sending half. -/
def MaySend (s : SendState) (f : Frame) : Prop :=
  match f with
  | .stream .. => s = .ready ∨ s = .send ∨ s = .dataSent
  | .streamDataBlocked .. => s = .ready ∨ s = .send
  | .resetStream .. => s = .ready ∨ s = .send ∨ s = .dataSent ∨ s = .resetSent
  | _ => True

/-- RFC 9000 sections 3.2, 3.3 and 19.5: receive-side control permissions.
The engine uses STOP_SENDING only in Recv and Size Known, as in section 19.5. -/
def MayReceiveControl (s : ReceiveState) (f : Frame) : Prop :=
  match f with
  | .maxStreamData .. => s = .receive
  | .stopSending .. => s = .receive ∨ s = .sizeKnown
  | _ => True

/-- RFC 9000 sections 3.1 and 4.5: ACK includes every byte and the FIN itself. -/
def AllAcknowledged (s : Stream) : Prop :=
  s.finAcknowledged = true ∧ ∀ i, i < s.sendBytes.length → s.acknowledged i

/-- RFC 9000 sections 2.4, 3.1 and 3.2: commands and delivery feedback from
the engine interface. Frame sends are separate from application writes. -/
inductive Action where
  | receive (frame : Frame)
  | transmit (frame : Frame)
  | grant (id more : Nat)
  | write (id : Nat) (bytes : List UInt8)
  | finish (id : Nat)
  | reset (id error : Nat)
  | read (id more : Nat)
  | stop (id error : Nat)
  | deliver (id : Nat) (bytes : List UInt8)
  | endRead (id : Nat)
  | readReset (id : Nat)
  | acknowledge (frame : Frame)
  | lost (frame : Frame)
  | open (unidirectional : Bool)
  | close (application : Bool) (error : Nat)
  | closed
  | retire (id : Nat)
  deriving DecidableEq

/-- RFC 9000 sections 2.4, 3 and 4: local stream operations, their exact effects,
and the corresponding state changes. No edge silently authorizes an invalid send. -/
inductive StreamStep : Stream → Action → List Effect → Stream → Prop where
  | grant (live : s.send = .ready ∨ s.send = .send) (notFinished : s.sendFinal = none)
      (credit : s.sendBytes.length + s.writeCredit + more ≤ s.peerLimit) :
      StreamStep s (.grant s.id more) [.deliver (.writable s.id more)]
        { s with writeCredit := s.writeCredit + more }
  | write (live : s.send = .ready ∨ s.send = .send) (notFinished : s.sendFinal = none)
      (credit : bytes.length ≤ s.writeCredit) :
      StreamStep s (.write s.id bytes) []
        { s with sendBytes := s.sendBytes ++ bytes, writeCredit := s.writeCredit - bytes.length }
  | finish (live : s.send = .ready ∨ s.send = .send) (first : s.sendFinal = none) :
      StreamStep s (.finish s.id) []
        { s with sendFinal := some s.sendBytes.length, writeCredit := 0 }
  | transmit (content : Content s offset bytes)
      (permission : MaySend s.send (.stream s.id offset bytes fin))
      (credit : offset + bytes.length ≤ s.peerLimit ∧ offset + bytes.length < bound)
      (final : fin = true → s.sendFinal = some (offset + bytes.length) ∧
        offset + bytes.length = s.sendBytes.length)
      (range : ∀ size, s.sendFinal = some size → offset + bytes.length ≤ size)
      (finished : fin = true → ∀ i, i < s.sendBytes.length →
        s.sent i ∨ offset ≤ i ∧ i < offset + bytes.length)
      (resend : s.send = .dataSent → ∀ i, offset ≤ i → i < offset + bytes.length → s.sent i)
      (phase : if s.send = .dataSent then next = .dataSent
               else SendStep s.send (if fin then .finish else .data) next) :
      StreamStep s (.transmit (.stream s.id offset bytes fin))
        [.wire (.stream s.id offset bytes fin)]
        { s with
          send := next, emitted := max s.emitted (offset + bytes.length),
          sent := fun i => s.sent i ∨ offset ≤ i ∧ i < offset + bytes.length }
  | blocked (phase : SendStep s.send .blocked .send) (atLimit : s.sendBytes.length ≥ s.peerLimit) :
      StreamStep s (.transmit (.streamDataBlocked s.id s.peerLimit))
        [.wire (.streamDataBlocked s.id s.peerLimit)] { s with send := .send }
  | reset (live : s.send = .ready ∨ s.send = .send ∨ s.send = .dataSent) (code : error < bound) :
      StreamStep s (.reset s.id error)
        [.wire (resetFrame (resetSend s error)), .deliver (.reset s.id true error)] (resetSend s error)
  | retransmitReset (phase : s.send = .resetSent) :
      StreamStep s (.transmit (resetFrame s)) [.wire (resetFrame s)] s
  | acknowledge (phase : s.send = .send ∨ s.send = .dataSent)
      (sent : ∀ i, offset ≤ i → i < offset + bytes.length → s.sent i)
      (content : Content s offset bytes)
      (finSent : fin = true → s.send = .dataSent ∧ s.sendFinal = some (offset + bytes.length))
      (updated : t = { s with
        acknowledged := fun i => s.acknowledged i ∨ offset ≤ i ∧ i < offset + bytes.length,
        finAcknowledged := s.finAcknowledged || fin })
      (next : u = { t with send := if s.send = .dataSent ∧ AllAcknowledged t
                                  then .dataReceived else s.send }) :
      StreamStep s (.acknowledge (.stream s.id offset bytes fin)) [] u
  | acknowledgeReset (phase : s.send = .resetSent) :
      StreamStep s (.acknowledge (resetFrame s)) [] { s with send := .resetReceived }
  | read (enabled : ¬ ReceiveTerminal s.receive) :
      StreamStep s (.read s.id more) [] { s with readCredit := s.readCredit + more }
  | deliver (live : s.receive = .receive ∨ s.receive = .sizeKnown ∨ s.receive = .dataReceived)
      (accepting : s.stopped = false) (credit : bytes.length ≤ s.readCredit)
      (nonempty : bytes ≠ [])
      (content : ∀ i b, bytes[i]? = some b → s.receiveBytes (s.read + i) = some b)
      (range : s.read + bytes.length ≤ s.high) :
      StreamStep s (.deliver s.id bytes) [.deliver (.data s.id s.read bytes)]
        { s with read := s.read + bytes.length, readCredit := s.readCredit - bytes.length }
  | endRead (phase : s.receive = .dataReceived) (complete : s.finalSize = some s.read) :
      StreamStep s (.endRead s.id) [.deliver (.«end» s.id)] { s with receive := .dataRead }
  | readReset (phase : s.receive = .resetReceived) :
      StreamStep s (.readReset s.id) [.deliver (.reset s.id false s.receiveError)]
        { s with receive := .resetRead }
  | stop (phase : s.receive = .receive ∨ s.receive = .sizeKnown) (code : error < bound) :
      StreamStep s (.stop s.id error) [.wire (.stopSending s.id error)]
        { s with stopped := true, receiveError := error }
  | retransmitStop (phase : s.receive = .receive ∨ s.receive = .sizeKnown) (stopped : s.stopped = true) :
      StreamStep s (.transmit (.stopSending s.id s.receiveError))
        [.wire (.stopSending s.id s.receiveError)] s
  | discard (phase : s.receive = .dataReceived) :
      StreamStep s (.stop s.id error) [] { s with stopped := true, read := s.high, receive := .dataRead }
  | advertiseStreamData (phase : s.receive = .receive)
      (monotone : s.receiveLimit ≤ maximum) (range : maximum < bound) :
      StreamStep s (.transmit (.maxStreamData s.id maximum)) [.wire (.maxStreamData s.id maximum)]
        { s with receiveLimit := maximum }
  | lost (wasSent : f = .stream s.id offset bytes fin ∨ f = resetFrame s ∨
        f = .maxStreamData s.id maximum ∨ f = .stopSending s.id error) :
      StreamStep s (.lost f) [] s

/-- RFC 9000 sections 2.4 and 4.1: local operations share one connection gate;
credit updates never wait for a BLOCKED frame. Connection closure is implicit
closure of every stream, without destroying their accounting histories. -/
inductive MachineStep : Machine → Action → List Effect → Machine → Prop where
  | receive : MachineStep m (.receive f) (input m f).2 (input m f).1
  | stream (live : m.closed = false) (member : s ∈ m.streams)
      (step : StreamStep s a effects t)
      (sendCredit : emitted (replace m t) ≤ m.peerMaxData)
      (reserved : claimed (replace m t) ≤ m.peerMaxData) :
      MachineStep m a effects (replace m t)
  | open (live : m.closed = false)
      (kind : k = (if m.server then 1 else 0) + (if uni then 2 else 0))
      (credit : m.nextNames k < m.nameLimit k ∧ m.nextNames k < streamBound)
      (name : streamId = 4 * m.nextNames k + k) :
      MachineStep m (.open uni) [.deliver (.opened streamId true)] (openThrough m streamId).1
  | blocked (live : m.closed = false)
      (kind : k = (if m.server then 1 else 0) + (if uni then 2 else 0))
      (limit : m.nameLimit k ≤ m.nextNames k) :
      MachineStep m (.open uni) [.deliver (.blocked uni)] m
  | maxData (live : m.closed = false) (credit : m.receiveMaxData ≤ maximum) (range : maximum < bound) :
      MachineStep m (.transmit (.maxData maximum)) [.wire (.maxData maximum)]
        { m with receiveMaxData := maximum }
  | maxStreams (live : m.closed = false)
      (kind : k = (if m.server then 0 else 1) + (if uni then 2 else 0))
      (credit : m.nameLimit k ≤ maximum) (range : maximum ≤ streamBound) :
      MachineStep m (.transmit (.maxStreams uni maximum)) [.wire (.maxStreams uni maximum)]
        { m with nameLimit := fun j => if j = k then maximum else m.nameLimit j }
  | dataBlocked (live : m.closed = false) (atLimit : emitted m = m.peerMaxData) :
      MachineStep m (.transmit (.dataBlocked m.peerMaxData)) [.wire (.dataBlocked m.peerMaxData)] m
  | streamsBlocked (live : m.closed = false)
      (kind : k = (if m.server then 1 else 0) + (if uni then 2 else 0))
      (atLimit : m.nextNames k = m.nameLimit k) :
      MachineStep m (.transmit (.streamsBlocked uni (m.nameLimit k)))
        [.wire (.streamsBlocked uni (m.nameLimit k))] m
  | retire (live : m.closed = false) (member : s ∈ m.streams)
      (send : SendTerminal s.send) (receive : ReceiveTerminal s.receive) :
      MachineStep m (.retire s.id) [.deliver (.closed s.id)] m
  | close (live : m.closed = false) (code : error < bound) :
      MachineStep m (.close app error) [.wire (.close app error), .deliver (.connectionClosed none)]
        { m with closed := true }
  | closed : MachineStep m .closed [.deliver (.connectionClosed none)] { m with closed := true }

/-- RFC 9000 sections 2.2 and 3: an infinite execution includes its actual
inputs, outputs and states. There is no assumption that the environment is fair. -/
structure Run where
  state : Nat → Machine
  action : Nat → Action
  effects : Nat → List Effect
  step : ∀ n, MachineStep (state n) (action n) (effects n) (state (n + 1))

/-- RFC 9000 sections 2.2 and 4.4: eventuality includes the current position. -/
def Eventually (n : Nat) (p : Nat → Prop) : Prop := ∃ k, n ≤ k ∧ p k

/-- RFC 9000 sections 3.1, 3.2 and 3.5: a continuously enabled transport output
is eventually selected. This assumes scheduling and available output buffers;
it imposes no obligation on the application to finish, read, or write. -/
def WeakFair (r : Run) (enabled : Machine → Prop) (occurs : Action → List Effect → Prop) : Prop :=
  ∀ n, (∀ k, n ≤ k → enabled (r.state k)) →
    Eventually n (fun k => occurs (r.action k) (r.effects k))

/-- RFC 9000 sections 2.2 and 3.1: a frame covers a particular stream byte. -/
def Covers (id i : Nat) (f : Frame) : Prop :=
  ∃ offset bytes fin, f = .stream id offset bytes fin ∧ offset ≤ i ∧ i < offset + bytes.length

/-- RFC 9000 sections 3.1 and 4.4: reset abandons a sending obligation,
while acknowledgement discharges it. Connection termination discharges all streams. -/
def ByteResolved (m : Machine) (id i : Nat) : Prop :=
  m.closed = true ∨ ∃ s ∈ m.streams, s.id = id ∧
    (s.acknowledged i ∨ s.send = .resetSent ∨ s.send = .resetReceived)

/-- RFC 9000 sections 3.1 and 4.5: transport scheduling must keep retransmitting
each unresolved byte. This is a fairness assumption, not an unconditional RFC
liveness guarantee in a network that can discard every packet. -/
def RetransmissionFair (r : Run) : Prop :=
  ∀ id i n, (∀ k, n ≤ k → ¬ ByteResolved (r.state k) id i) →
    (∃ s ∈ (r.state n).streams, s.id = id ∧ s.sent i) →
    ∀ k, n ≤ k → Eventually k (fun j => ∃ f, r.action j = .transmit f ∧ Covers id i f)

/-- RFC 9000 sections 2.2 and 3.1: fair delivery and acknowledgement at the
authenticated lower neighbor. Infinitely retransmitted bytes cannot be lost forever. -/
def NetworkFair (r : Run) : Prop :=
  ∀ id i n,
    (∀ k, n ≤ k → Eventually k (fun j => ∃ f, r.action j = .transmit f ∧ Covers id i f)) →
    Eventually n (fun j => (∃ f, r.action j = .acknowledge f ∧ Covers id i f) ∨
      (r.state j).closed = true)

/-- RFC 9000 sections 2.2 and 3.1: sent bytes eventually are acknowledged or
abandoned by stream reset or connection termination. Fairness is explicit. -/
def ByteProgress (r : Run) : Prop :=
  RetransmissionFair r → NetworkFair r →
    ∀ n s, s ∈ (r.state n).streams → ∀ i, s.sent i →
      Eventually n (fun k => ByteResolved (r.state k) s.id i)

/-- RFC 9000 section 3.2: only a contiguous available byte with application
credit is currently deliverable. Aborted reading creates no delivery obligation. -/
def Readable (m : Machine) (id i : Nat) : Prop :=
  m.closed = false ∧ ∃ s ∈ m.streams, s.id = id ∧ s.read = i ∧
    i < s.high ∧ s.readCredit > 0 ∧ s.stopped = false ∧
    (s.receive = .receive ∨ s.receive = .sizeKnown ∨ s.receive = .dataReceived) ∧
    ∃ b, s.receiveBytes i = some b

/-- RFC 9000 sections 2.4 and 3.2: a byte is delivered, or reading terminates. -/
def ReadResolved (m : Machine) (id i : Nat) : Prop :=
  m.closed = true ∨ ∃ s ∈ m.streams, s.id = id ∧
    (i < s.read ∨ s.stopped = true ∨ s.receive = .resetReceived ∨ s.receive = .resetRead)

/-- RFC 9000 sections 2.4 and 3.2: progress with application credit assumes
fair selection of the delivery output. The application need not supply more credit. -/
def ReadProgress (r : Run) : Prop :=
  (∀ id i, WeakFair r (fun m => Readable m id i)
    (fun _ effects => ∃ offset bytes, .deliver (.data id offset bytes) ∈ effects ∧
      offset ≤ i ∧ i < offset + bytes.length)) →
    ∀ n id i, Readable (r.state n) id i →
      Eventually n (fun k => ReadResolved (r.state k) id i)

/-- RFC 9000 sections 3.5 and 4.5: fair peer response to STOP_SENDING means the
peer schedules RESET_STREAM (or completes its FIN), and the lower transport
eventually delivers one of those final-size frames or reports connection close.
This assumption concerns the remote endpoint, which is not a local MachineStep. -/
def PeerFinalFair (r : Run) : Prop :=
  ∀ n id error, .wire (.stopSending id error) ∈ r.effects n →
    Eventually n (fun k => (∃ code size, r.action k = .receive (.resetStream id code size)) ∨
      (∃ offset bytes, r.action k = .receive (.stream id offset bytes true)) ∨
      (r.state k).closed = true)

/-- RFC 9000 sections 3.5 and 4.4: cancellation eventually resolves final-size
accounting, assuming a fair remote peer and transport. Invalid responses close. -/
def CancellationProgress (r : Run) : Prop :=
  PeerFinalFair r → ∀ n id error, .wire (.stopSending id error) ∈ r.effects n →
    Eventually n (fun k => (r.state k).closed = true ∨
      ∃ s ∈ (r.state k).streams, s.id = id ∧ s.finalSize.isSome = true)

/-- RFC 9000 sections 3.1 and 4.5: FIN and RESET_STREAM carry final sizes and
must be retransmitted reliably, even for a stream with no payload bytes. -/
def FinalFrame (id : Nat) (f : Frame) : Prop :=
  (∃ offset bytes, f = .stream id offset bytes true) ∨
  (∃ error size, f = .resetStream id error size)

/-- RFC 9000 section 3.1: final-size transmission finishes only on acknowledgement
or abandonment, not merely on emission of a FIN or RESET_STREAM. -/
def SendResolved (m : Machine) (id : Nat) : Prop :=
  m.closed = true ∨ ∃ s ∈ m.streams, s.id = id ∧
    (s.send = .dataReceived ∨ s.send = .resetReceived)

/-- RFC 9000 sections 3.1 and 4.5: only an unacknowledged FIN or reset needs
final-size retransmission; FIN acknowledgement does not acknowledge every byte. -/
def FinalPending (m : Machine) (id : Nat) : Prop :=
  m.closed = false ∧ ∃ s ∈ m.streams, s.id = id ∧
    (s.send = .resetSent ∨ s.send = .dataSent ∧ s.finAcknowledged = false)

/-- RFC 9000 sections 3.1 and 4.5: scheduling and transport fairness for final
size frames, separately from per-byte fairness so empty streams are covered. -/
def FinalFair (r : Run) : Prop :=
  (∀ n id, (∀ k, n ≤ k → FinalPending (r.state k) id) →
    ∀ k, n ≤ k → Eventually k (fun j => ∃ f, FinalFrame id f ∧
      (.wire f ∈ r.effects j))) ∧
  (∀ n id, (∀ k, n ≤ k → Eventually k (fun j =>
      ∃ f, FinalFrame id f ∧ .wire f ∈ r.effects j)) →
    Eventually n (fun j => (∃ f, FinalFrame id f ∧ r.action j = .acknowledge f) ∨
      (r.state j).closed = true))

/-- RFC 9000 sections 3.1 and 4.5: after FIN or reset, both final-size feedback
and byte feedback are needed to reach a terminal sending state. -/
def TerminationProgress (r : Run) : Prop :=
  RetransmissionFair r → NetworkFair r → FinalFair r →
    ∀ n s, s ∈ (r.state n).streams → (s.send = .dataSent ∨ s.send = .resetSent) →
      Eventually n (fun k => SendResolved (r.state k) s.id)

/-- RFC 9000 section 3.1: exactly the RFC terminal or absent send halves are stuck. -/
theorem send_stuck_iff_terminal (s : SendState) :
    (¬ ∃ message t, SendStep s message t) ↔ SendTerminal s := by
  constructor
  · intro h
    cases s with
    | disabled => exact Or.inl rfl
    | dataReceived => exact Or.inr (Or.inl rfl)
    | resetReceived => exact Or.inr (Or.inr rfl)
    | ready => exact (h ⟨_, _, SendStep.data (Or.inl rfl)⟩).elim
    | send => exact (h ⟨_, _, SendStep.data (Or.inr rfl)⟩).elim
    | dataSent => exact (h ⟨_, _, SendStep.acknowledge⟩).elim
    | resetSent => exact (h ⟨_, _, SendStep.acknowledgeReset⟩).elim
  · intro terminal
    rcases terminal with rfl | rfl | rfl <;>
      rintro ⟨_, _, step⟩ <;> cases step <;> simp_all

/-- RFC 9000 section 3.2: exactly the RFC terminal or absent receive halves are stuck. -/
theorem receive_stuck_iff_terminal (s : ReceiveState) :
    (¬ ∃ message t, ReceiveStep s message t) ↔ ReceiveTerminal s := by
  constructor
  · intro h
    cases s with
    | disabled => exact Or.inl rfl
    | dataRead => exact Or.inr (Or.inl rfl)
    | resetRead => exact Or.inr (Or.inr rfl)
    | receive => exact (h ⟨_, _, ReceiveStep.data (Or.inl rfl)⟩).elim
    | sizeKnown => exact (h ⟨_, _, ReceiveStep.complete⟩).elim
    | dataReceived => exact (h ⟨_, _, ReceiveStep.read⟩).elim
    | resetReceived => exact (h ⟨_, _, ReceiveStep.readReset⟩).elim
  · intro terminal
    rcases terminal with rfl | rfl | rfl <;>
      rintro ⟨_, _, step⟩ <;> cases step <;> simp_all

/-- RFC 9000 section 3.3: terminal send halves cannot emit any sender frame. -/
theorem terminal_send_forbidden (h : SendTerminal s) :
    ¬ MaySend s (.stream id offset bytes fin) ∧
    ¬ MaySend s (.streamDataBlocked id maximum) ∧
    ¬ MaySend s (.resetStream id error size) := by
  rcases h with h | h | h <;> subst s <;> simp [MaySend]

/-- RFC 9000 section 3.3: after RESET_STREAM no more STREAM or blocked frames. -/
theorem reset_forbids_data :
    ¬ MaySend .resetSent (.stream id offset bytes fin) ∧
    ¬ MaySend .resetSent (.streamDataBlocked id maximum) := by
  simp [MaySend]

/-- RFC 9000 sections 3.2 and 19.10: advertising stream credit requires Recv. -/
theorem advertise_requires_receive (h : MayReceiveControl s (.maxStreamData id maximum)) :
    s = .receive := h

/-- RFC 9000 sections 19.4 through 19.14: every incoming frame has a transition,
including malformed or delayed frames. This does not assume an idle escape edge. -/
theorem input_total (m : Machine) (f : Frame) :
    ∃ effects next, MachineStep m (.receive f) effects next :=
  ⟨_, _, MachineStep.receive⟩

/-- RFC 9000 sections 2.1 and 4: names and flow-control obligations have a live
initial witness; the invariants are not contradictory. -/
theorem consistent : ∃ m : Machine, m.closed = false ∧ Names m ∧ FlowControl m := by
  refine ⟨{
    server := false, streams := [], nextNames := fun _ => 0,
    nameLimit := fun _ => 0, initialPeerLimit := fun _ => 0,
    initialReceiveLimit := fun _ => 0, peerMaxData := 0, receiveMaxData := 0,
    closed := false }, ?_⟩
  simp [Names, FlowControl, emitted, received, claimed, streamBound]

/-- RFC 9000 sections 2.1 and 3.2: opening never retires earlier streams. -/
theorem open_retains (h : s ∈ m.streams) : s ∈ (openThrough m id).1.streams := by
  simp only [openThrough, List.mem_append]
  exact Or.inl h

/-- RFC 9000 sections 2.1 and 4.6: cumulative stream counters cannot decrease. -/
theorem open_monotone : m.nextNames kind ≤ (openThrough m id).1.nextNames kind := by
  by_cases same : kind = id % 4
  · subst kind; simp [openThrough]
  · simp [openThrough, same]

/-- RFC 9000 section 2.1: an encoded name has exactly its type and sequence. -/
theorem name_parts (hk : kind < 4) :
    (4 * n + kind) % 4 = kind ∧ (4 * n + kind) / 4 = n := by omega

/-- RFC 9000 sections 2.1 and 4.6: all permitted stream sequences fit in 62 bits. -/
theorem name_within_bound (sequence : n < streamBound) (kindBound : kind < 4) :
    4 * n + kind < bound := by
  simp only [streamBound, bound] at *
  omega

/-- RFC 9000 section 2.1: different stream sequences or types cannot share an ID. -/
theorem name_injective (left : kind < 4) (right : otherKind < 4)
    (same : 4 * n + kind = 4 * other + otherKind) : n = other ∧ kind = otherKind := by omega

/-- RFC 9000 sections 2.1 and 3.2: created names cover the entire missing interval. -/
theorem open_covers (lo : m.nextNames (id % 4) ≤ n) (hi : n ≤ id / 4) :
    ∃ s ∈ (openThrough m id).2, s.id = 4 * n + id % 4 := by
  refine ⟨initial m (4 * (m.nextNames (id % 4) + (n - m.nextNames (id % 4))) + id % 4), ?_, ?_⟩
  · simp only [openThrough, List.mem_map, List.mem_range]
    exact ⟨n - m.nextNames (id % 4), by omega, rfl⟩
  · simp only [initial]
    omega

/-- RFC 9000 section 2.1: no newly created name reuses an existing name. -/
theorem open_fresh (names : Names m) (created : s ∈ (openThrough m id).2)
    (old : t ∈ m.streams) : s.id ≠ t.id := by
  simp only [openThrough, List.mem_map, List.mem_range] at created
  obtain ⟨n, hn, rfl⟩ := created
  have ht := (names.2.1 t old).2
  have parts := name_parts (n := m.nextNames (id % 4) + n) (Nat.mod_lt id (by omega : 0 < 4))
  simp only [initial]
  intro eq
  rw [← eq, parts.1, parts.2] at ht
  omega

/-- RFC 9000 section 2.2: previously accepted byte data never changes. -/
theorem insert_preserves (h : old i = some b) : insertBytes old offset bytes i = some b := by
  simp [insertBytes, h]

/-- RFC 9000 sections 2.2 and 3.2: a new in-range byte fills its own offset. -/
theorem insert_fills (empty : old (offset + i) = none) (h : bytes[i]? = some b) :
    insertBytes old offset bytes (offset + i) = some b := by
  simpa [insertBytes, empty] using h

/-- RFC 9000 section 3.2: a gap precludes completion, regardless of duplicates. -/
theorem gap_prevents_complete (gap : bytes i = none) (inside : i < size) : ¬ Complete bytes size := by
  intro complete
  obtain ⟨b, hb⟩ := complete i inside
  rw [gap] at hb
  contradiction

/-- RFC 9000 sections 4.1 and 19.10: retransmitting offsets below the high-water
mark does not consume additional stream or connection credit. -/
theorem retransmission_no_credit (s : Stream) (range : endOffset ≤ s.high) :
    max s.high endOffset - s.high = 0 := by omega

/-- RFC 9000 sections 4.5 and 19.8: an accepted STREAM range is bounded,
consistent with any known final size, and cannot exceed its receive window. -/
theorem receive_data_safe (h : receiveData s offset bytes fin = .ok t) :
    offset + bytes.length < bound ∧ ConsistentSize s (offset + bytes.length) fin ∧
    offset + bytes.length ≤ s.receiveLimit ∧
    t.high = max s.high (offset + bytes.length) ∧
    t.finalSize = (if fin then some (offset + bytes.length) else s.finalSize) ∧
    t.send = s.send := by
  unfold receiveData at h
  split at h
  · contradiction
  next hb =>
    split at h
    · contradiction
    next hs =>
      split at h
      · contradiction
      next hc =>
        cases h
        exact ⟨by omega, by simpa using hs, by omega, rfl, rfl, rfl⟩

/-- RFC 9000 section 4.5: once known, final size is immutable, including FIN duplicates. -/
theorem receive_final_immutable (known : s.finalSize = some size)
    (h : receiveData s offset bytes fin = .ok t) : t.finalSize = some size := by
  have safe := receive_data_safe h
  rw [safe.2.2.2.2.1]
  cases fin with
  | false => exact known
  | true => simp only [↓reduceIte]; rw [(safe.2.1.1 size known).2 rfl]

/-- RFC 9000 section 3.2: reception enters Data Recvd exactly on complete
coverage of the known final size, including a FIN that fills the last gap. -/
theorem receive_completion_exact (active : s.receive = .receive ∨ s.receive = .sizeKnown)
    (h : receiveData s offset bytes fin = .ok t) (known : t.finalSize = some size) :
    t.receive = .dataReceived ↔ Complete t.receiveBytes size := by
  unfold receiveData at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · cases h
        dsimp only at known ⊢
        simp only [active, true_or, ↓reduceIte] at known ⊢
        rw [known]
        simp

/-- RFC 9000 sections 4.4 and 4.5: accepted reset charges its whole final size,
including bytes never received, and leaves the opposite half unchanged. -/
theorem receive_reset_safe (h : receiveReset s error size = .ok t) :
    size < bound ∧ ConsistentSize s size true ∧ size ≤ s.receiveLimit ∧
    t.high = size ∧ t.finalSize = some size ∧ t.send = s.send ∧ t.peerLimit = s.peerLimit := by
  unfold receiveReset at h
  split at h
  · contradiction
  next hb =>
    split at h
    · contradiction
    next hs =>
      split at h
      · contradiction
      next hc =>
        cases h
        exact ⟨by omega, by simpa using hs, by omega, rfl, rfl, rfl, rfl⟩

/-- RFC 9000 section 4.5: a late reset cannot revise a previously known final size. -/
theorem reset_final_immutable (known : s.finalSize = some size)
    (h : receiveReset s error finalSize = .ok t) : t.finalSize = some size := by
  have safe := receive_reset_safe h
  have agrees := (safe.2.1.1 size known).2 rfl
  rw [safe.2.2.2.2.1, agrees]

/-- RFC 9000 sections 4.1 and 19.9: accepted aggregate data fits connection credit. -/
theorem accept_within_connection (h : accept m s = .ok next) : received next ≤ m.receiveMaxData := by
  dsimp only [accept] at h
  split at h
  next credit => cases h; exact credit
  · contradiction

/-- RFC 9000 section 4.1: a smaller MAX value cannot reduce usable credit. -/
theorem lower_limit_ignored {maximum limit : Nat} (smaller : maximum ≤ limit) :
    max limit maximum = limit := by omega

/-- RFC 9000 sections 4.1 and 19.9: valid MAX_DATA only increases the peer window. -/
theorem max_data_monotone (h : receiveFrame m (.maxData maximum) = .ok (next, effects)) :
    m.peerMaxData ≤ next.peerMaxData := by
  simp only [receiveFrame] at h
  split at h
  · contradiction
  · cases h; exact Nat.le_max_left _ _

/-- RFC 9000 sections 4.1, 4.6 and 19.19: errors cannot leave a live connection. -/
theorem error_closes (live : m.closed = false) (h : receiveFrame m f = .error e) :
    (input m f).1.closed = true ∧
    .deliver (.connectionClosed (some e)) ∈ (input m f).2 := by
  simp [input, live, h]

/-- RFC 9000 section 19.19: closed connections cannot emit new stream frames. -/
theorem closed_input_absorbing (closed : m.closed = true) :
    (input m f).1 = m ∧ (input m f).2 = [] := by simp [input, closed]

/-- RFC 9000 section 2.2: delivery advances exactly through the contiguous
application-visible prefix, with no gaps and without duplicating consumed bytes. -/
theorem deliver_ordered (h : StreamStep s (.deliver streamId bytes) effects t) :
    t.read = s.read + bytes.length ∧ bytes.length ≤ s.readCredit ∧
    (∀ i b, bytes[i]? = some b → s.receiveBytes (s.read + i) = some b) := by
  cases h with
  | deliver _ _ credit _ content _ => exact ⟨rfl, credit, content⟩

/-- RFC 9000 section 3.2: an end notification requires consumption up to final size. -/
theorem end_requires_consumption (h : StreamStep s (.endRead streamId) effects t) :
    s.receive = .dataReceived ∧ s.finalSize = some s.read ∧ t.receive = .dataRead := by
  cases h with
  | endRead phase complete => exact ⟨phase, complete, rfl⟩

/-- RFC 9000 sections 4.4 and 3.5: resetting transmission preserves the receiving
half and both of its flow-control and consumption positions. -/
theorem reset_preserves_receive :
    (resetSend s error).receive = s.receive ∧
    (resetSend s error).high = s.high ∧
    (resetSend s error).receiveLimit = s.receiveLimit ∧
    (resetSend s error).read = s.read := ⟨rfl, rfl, rfl, rfl⟩

/-- RFC 9000 section 4.5: a reset after sending FIN uses the same wire final size. -/
theorem reset_preserves_sent_final (phase : s.send = .dataSent) (known : s.sendFinal = some size) :
    (resetSend s error).sendFinal = some size := by simp [resetSend, phase, known]

/-- RFC 9000 section 2.2: local operations only append to the byte history;
all retransmissions are checked against that persistent history by Content. -/
theorem send_history_preserved (h : StreamStep s a effects t) :
    ∃ tail, t.sendBytes = s.sendBytes ++ tail := by
  cases h <;> first
    | exact ⟨_, rfl⟩
    | exact ⟨[], by simp_all [resetSend]⟩

/-- RFC 9000 sections 2.2 and 4.1: connection send credit gates every STREAM output. -/
theorem transmit_within_connection
    (h : MachineStep m (.transmit (.stream streamId offset bytes fin)) effects next) :
    emitted next ≤ m.peerMaxData ∧ claimed next ≤ m.peerMaxData := by
  cases h with
  | stream _ _ _ credit reserved => exact ⟨credit, reserved⟩

/-- RFC 9000 section 3.1: emitting FIN cannot strand data that was never sent. -/
theorem fin_sends_all (h : StreamStep s (.transmit (.stream id offset bytes true)) effects t) :
    ∀ i, i < s.sendBytes.length → t.sent i := by
  cases h with
  | transmit _ _ _ _ _ finished _ _ => exact finished rfl

/-- RFC 9000 section 2.1: local operations cannot rename a stream. -/
theorem stream_id_preserved (h : StreamStep s a effects t) : t.id = s.id := by
  cases h <;> simp_all [resetSend]

/-- RFC 9000 sections 2.1 and 4.4: updating a present stream retains its new state. -/
theorem replace_contains (member : s ∈ m.streams) (same : t.id = s.id) :
    t ∈ (replace m t).streams := by
  apply List.mem_map.mpr
  exact ⟨s, member, by simp [same]⟩

/-- RFC 9000 sections 2.2 and 3.1: a covering frame acknowledgement records
its byte even when acknowledgement of the whole stream is still incomplete. -/
theorem local_acknowledgement_resolves
    (h : StreamStep s (.acknowledge (.stream id offset bytes fin)) effects t)
    (lo : offset ≤ i) (hi : i < offset + bytes.length) : t.id = id ∧ t.acknowledged i := by
  cases h with
  | acknowledge phase sent content finSent updated phaseEq =>
    subst_vars
    exact ⟨rfl, Or.inr ⟨lo, hi⟩⟩

/-- RFC 9000 sections 2.2 and 3.1: actual acknowledgement feedback for a covering
STREAM frame resolves that byte in the next connection state. -/
theorem acknowledgement_resolves (h : MachineStep m (.acknowledge f) effects next)
    (covers : Covers id i f) : ByteResolved next id i := by
  obtain ⟨offset, bytes, fin, rfl, lo, hi⟩ := covers
  cases h with
  | stream live member step credit reserved =>
    have resolves := local_acknowledgement_resolves step lo hi
    exact Or.inr ⟨_, replace_contains member (stream_id_preserved step), resolves.1, Or.inl resolves.2⟩

/-- RFC 9000 sections 2.2 and 3.1: fair retransmission and fair authenticated
delivery imply acknowledgement or reset/connection termination for every sent byte. -/
theorem byte_progress (r : Run) : ByteProgress r := by
  intro retransmit network n s member i sent
  by_contra never
  have unresolved : ∀ k, n ≤ k → ¬ ByteResolved (r.state k) s.id i := by
    intro k hk resolved
    exact never ⟨k, hk, resolved⟩
  have repeated := retransmit s.id i n unresolved ⟨s, member, rfl, sent⟩
  obtain ⟨k, hk, ack | closed⟩ := network s.id i n repeated
  · obtain ⟨f, action, covers⟩ := ack
    have step := r.step k
    rw [action] at step
    exact unresolved (k + 1) (by omega) (acknowledgement_resolves step covers)
  · exact unresolved k hk (Or.inl closed)

/-- RFC 9000 section 4.2: credit advertisement has no prerequisite BLOCKED input. -/
theorem advertise_without_blocked (live : m.closed = false)
    (increase : m.receiveMaxData ≤ maximum) (range : maximum < bound) :
    ∃ effects next, MachineStep m (.transmit (.maxData maximum)) effects next :=
  ⟨_, _, MachineStep.maxData live increase range⟩

/-- RFC 9000 sections 19.4, 19.5, 19.8, 19.10 and 19.13: a frame for the
wrong unidirectional half is rejected before it can alter stream state. -/
theorem wrong_direction_rejected (encoded : id < bound)
    (wrong : id % 4 ≥ 2 ∧ Local m id ≠ sending) :
    prepare m id sending = .error .streamState := by
  simp [prepare, Nat.not_le.mpr encoded, wrong]

/-- RFC 9000 sections 3.5 and 19.5: STOP_SENDING on Ready, Send, or Data Sent
immediately produces a RESET_STREAM in the engine's chosen permitted policy. -/
theorem stop_requires_reset (code : error < bound)
    (prepared : prepare m id true = .ok (p, s))
    (live : s.send = .ready ∨ s.send = .send ∨ s.send = .dataSent) :
    ∃ next effects, receiveFrame m (.stopSending id error) = .ok (next, effects) ∧
      .wire (resetFrame (resetSend s error)) ∈ effects := by
  simp only [receiveFrame, ite_eq_right (Nat.not_le.mpr code), prepared]
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp [live]

end QuicStreamSpec
