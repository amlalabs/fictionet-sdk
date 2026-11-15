import Aeneas

/- Modbus Application Protocol V1.1b3, sections 4, 6.1 through 6.6,
6.11, 6.12 and 7; Messaging on TCP/IP Implementation Guide V1.0b,
sections 3.1 and 4.4. These are the protocol's normative documents.
https://www.modbus.org/file/secure/modbusprotocolspecification.pdf
https://www.modbus.org/file/secure/messagingimplementationguide.pdf

The connection is already established. Requests below are decoded PDUs;
byte framing is specified separately. The client has one transaction. The server owns a bounded, timed table
of questions for application code. Image operations below specify the
application's register behavior, independently of the engine. -/

namespace Spec

inductive Phase where
  | idle | sending | waiting | reply | closed
  deriving DecidableEq

inductive Event where
  | submit | sent | accept | deliver | close
  deriving DecidableEq

inductive Allowed : Phase → Event → Phase → Prop where
  | submit : Allowed .idle .submit .sending
  | sent : Allowed .sending .sent .waiting
  | accept : Allowed .waiting .accept .reply
  | deliver : Allowed .reply .deliver .idle
  | close (s) : Allowed s .close .closed

structure Header where
  transaction : Nat
  protocol : Nat
  length : Nat
  unit : Nat

def Header.Valid (h : Header) : Prop :=
  h.transaction < 65536 ∧ h.protocol = 0 ∧ 2 ≤ h.length ∧
  h.length ≤ 254 ∧ h.unit < 256

-- A prefix may wait for more bytes; a complete ADU consumes exactly its
-- MBAP length plus the six bytes before the unit identifier.
inductive Framing : List Nat → List Nat → List Nat → Prop where
  | complete (h : Header) (headerWire pdu suffix : List Nat)
      (valid : h.Valid) (headerSize : headerWire.length = 7)
      (payloadSize : pdu.length + 1 = h.length)
      (payloadBytes : ∀ byte ∈ pdu, byte < 256)
      (headerBytes : headerWire = [h.transaction / 256, h.transaction % 256,
        0, 0, h.length / 256, h.length % 256, h.unit]) :
      Framing (headerWire ++ pdu ++ suffix) (headerWire ++ pdu) suffix

inductive ReceiveState where
  | collecting (bytes : List Nat)
  | frame (packet rest : List Nat)
  | closed

inductive ReceiveEvent where
  | bytes (chunk : List Nat)
  | deliver
  | close

def CanFrame (bytes : List Nat) : Prop :=
  ∃ continuation packet rest, Framing (bytes ++ continuation) packet rest

inductive ReceiveTransition : ReceiveState → ReceiveEvent → ReceiveState → Prop where
  | incomplete (held chunk) (possible : CanFrame (held ++ chunk))
      (incomplete : ¬∃ packet rest, Framing (held ++ chunk) packet rest) :
      ReceiveTransition (.collecting held) (.bytes chunk) (.collecting (held ++ chunk))
  | complete (held chunk packet rest) (framed : Framing (held ++ chunk) packet rest) :
      ReceiveTransition (.collecting held) (.bytes chunk) (.frame packet rest)
  | invalid (held chunk) (impossible : ¬CanFrame (held ++ chunk)) :
      ReceiveTransition (.collecting held) (.bytes chunk) .closed
  | deliver (packet rest) : ReceiveTransition (.frame packet rest) .deliver (.collecting rest)
  | close (s) : ReceiveTransition s .close .closed

structure Request where
  transaction : Nat
  unit : Nat
  function : Nat
  address : Nat
  quantity : Nat
  values : List Nat

def supported (f : Nat) : Bool := f ∈ [1, 2, 3, 4, 5, 6, 15, 16]

def quantityValid (q : Request) : Bool :=
  match q.function with
  | 1 | 2 => 1 ≤ q.quantity && q.quantity ≤ 2000
  | 3 | 4 => 1 ≤ q.quantity && q.quantity ≤ 125
  | 5 | 6 => q.quantity == 1
  | 15 => 1 ≤ q.quantity && q.quantity ≤ 1968
  | 16 => 1 ≤ q.quantity && q.quantity ≤ 123
  | _ => false

def valuesValid (q : Request) : Bool :=
  match q.function with
  | 1 | 2 | 3 | 4 => q.values.isEmpty
  | 5 => q.values.length == 1 && q.values.all (fun v => v == 0 || v == 65280)
  | 6 => q.values.length == 1 && q.values.all (fun v => v < 65536)
  | 15 => q.values.length == q.quantity && q.values.all (fun v => v ≤ 1)
  | 16 => q.values.length == q.quantity && q.values.all (fun v => v < 65536)
  | _ => false

-- Parser errors precede process-image address validation. A zero-based
-- interval cannot extend past either the protocol or the local image.
def requestError (capacity : Nat) (q : Request) : Option Nat :=
  if !supported q.function then some 1
  else if !quantityValid q then some 3
  else if 65536 < q.address + q.quantity then some 2
  else if !valuesValid q then some 3
  else if capacity < q.address + q.quantity then some 2
  else none

structure Image where
  coils : Nat → Bool
  discreteInputs : Nat → Bool
  holdingRegisters : Nat → Nat
  inputRegisters : Nat → Nat

inductive Payload where
  | bits (bytes : List Nat)
  | registers (values : List Nat)
  | written (address value : Nat)
  | exception (code : Nat)

structure Response where
  transaction : Nat
  unit : Nat
  function : Nat
  payload : Payload

def exceptionFunction (f : Nat) : Nat := f ||| 128

def headerMatches (q : Request) (r : Response) : Prop :=
  r.transaction = q.transaction ∧ r.unit = q.unit ∧
  (r.function = q.function ∨ r.function = exceptionFunction q.function)

def responseMatches (q : Request) (r : Response) : Prop :=
  r.transaction = q.transaction ∧ r.unit = q.unit ∧
  match r.payload with
  | .exception code => r.function = exceptionFunction q.function ∧ code < 256
  | .bits bytes => r.function = q.function ∧ (q.function = 1 ∨ q.function = 2) ∧
      bytes.length = (q.quantity + 7) / 8 ∧ (∀ v ∈ bytes, v < 256) ∧
      (q.quantity % 8 = 0 ∨ bytes.getLast?.getD 0 < 2 ^ (q.quantity % 8))
  | .registers values => r.function = q.function ∧ (q.function = 3 ∨ q.function = 4) ∧
      values.length = q.quantity ∧ (∀ v ∈ values, v < 65536)
  | .written address value => r.function = q.function ∧ address = q.address ∧
      ((q.function = 5 ∨ q.function = 6) ∧ value = q.values.headD 0 ∨
       (q.function = 15 ∨ q.function = 16) ∧ value = q.quantity)

def bitBytes (cells : Nat → Bool) (q : Request) : List Nat :=
  (List.range ((q.quantity + 7) / 8)).map fun byte =>
    (List.range 8).foldl (fun packed bit =>
      let offset := 8 * byte + bit
      if offset < q.quantity && cells (q.address + offset)
      then packed + 2 ^ bit else packed) 0

def updateCells (cells : Nat → α) (q : Request) (value : Nat → α) : Nat → α :=
  fun address => if q.address ≤ address ∧ address < q.address + q.quantity
    then value (address - q.address) else cells address

def applyWrite (image : Image) (q : Request) : Image :=
  match q.function with
  | 5 => { image with coils := updateCells image.coils q (fun _ => q.values.headD 0 == 65280) }
  | 6 => { image with holdingRegisters := updateCells image.holdingRegisters q (fun _ => q.values.headD 0) }
  | 15 => { image with coils := updateCells image.coils q (fun i => q.values[i]?.getD 0 != 0) }
  | 16 => { image with holdingRegisters := updateCells image.holdingRegisters q (fun i => q.values[i]?.getD 0) }
  | _ => image

def normalResponse (image : Image) (q : Request) : Payload :=
  match q.function with
  | 1 => .bits (bitBytes image.coils q)
  | 2 => .bits (bitBytes image.discreteInputs q)
  | 3 => .registers ((List.range q.quantity).map (fun i => image.holdingRegisters (q.address + i)))
  | 4 => .registers ((List.range q.quantity).map (fun i => image.inputRegisters (q.address + i)))
  | 5 | 6 => .written q.address (q.values.headD 0)
  | _ => .written q.address q.quantity

def execute (capacity : Nat) (image : Image) (q : Request) : Image × Response :=
  match requestError capacity q with
  | some code => (image, ⟨q.transaction, q.unit, exceptionFunction q.function, .exception code⟩)
  | none => (applyWrite image q, ⟨q.transaction, q.unit, q.function, normalResponse image q⟩)

inductive ClientState where
  | idle
  | sending (q : Request) (deadline : Nat)
  | waiting (q : Request) (deadline : Nat)
  | reply (q : Request) (r : Response)
  | rejected
  | closed

inductive ClientEvent where
  | submit (q : Request) (now timeout : Nat)
  | transmit
  | receive (r : Response)
  | deliver
  | invalidHeader
  | invalidPdu
  | tick (now : Nat)
  | close
  | blocked

def deadline (now timeout : Nat) : Nat := min (now + timeout) 18446744073709551615

inductive ClientTransition : ClientState → ClientEvent → ClientState → Prop where
  | submit (q now timeout) (valid : requestError 65536 q = none) :
      ClientTransition .idle (.submit q now timeout) (.sending q (deadline now timeout))
  | reject (q now timeout) (invalid : requestError 65536 q ≠ none) :
      ClientTransition .idle (.submit q now timeout) .rejected
  | transmit (q deadline) : ClientTransition (.sending q deadline) .transmit (.waiting q deadline)
  | accept (q r deadline) (matched : responseMatches q r) :
      ClientTransition (.waiting q deadline) (.receive r) (.reply q r)
  | discard (q r deadline) (unmatched : ¬responseMatches q r) :
      ClientTransition (.waiting q deadline) (.receive r) (.waiting q deadline)
  | unsolicited (r) : ClientTransition .idle (.receive r) .idle
  | invalidPduWaiting (q deadline) :
      ClientTransition (.waiting q deadline) .invalidPdu (.waiting q deadline)
  | invalidPduIdle : ClientTransition .idle .invalidPdu .idle
  | deliver (q r) : ClientTransition (.reply q r) .deliver .idle
  | deliverRejected : ClientTransition .rejected .deliver .idle
  | expireSending (q deadline now) (expired : deadline ≤ now) :
      ClientTransition (.sending q deadline) (.tick now) .closed
  | expireWaiting (q deadline now) (expired : deadline ≤ now) :
      ClientTransition (.waiting q deadline) (.tick now) .closed
  | invalidHeader (s) : ClientTransition s .invalidHeader .closed
  | close (s) : ClientTransition s .close .closed
  | blocked (s) : ClientTransition s .blocked s

inductive SlotPhase where
  | offered
  | waiting
  | answered (response : Response)

structure Slot where
  key : Nat
  question : Request
  deadline : Nat
  phase : SlotPhase

def answerable (slot : Slot) (key now : Nat) : Prop :=
  (match slot.phase with | .waiting => True | _ => False) ∧ slot.key = key ∧ now < slot.deadline

def timeoutResponse (q : Request) : Response :=
  ⟨q.transaction, q.unit, exceptionFunction q.function, .exception 4⟩

def expire (now : Nat) (slot : Slot) : Slot :=
  match slot.phase with
  | .answered _ => slot
  | _ => if slot.deadline ≤ now then
      { slot with phase := .answered (timeoutResponse slot.question) }
    else slot

noncomputable def answer (key now : Nat) (response : Response) (slot : Slot) : Slot := by
  classical
  exact if answerable slot key now ∧ responseMatches slot.question response then
    { slot with phase := .answered response }
  else slot

structure ServerState where
  slots : List Slot
  nextName : Nat
  limit : Nat
  timeout : Nat
  closed : Bool

inductive ServerEvent where
  | receive (now : Nat) (q : Request)
  | offer (key : Nat)
  | answer (key now : Nat) (r : Response)
  | transmit (key : Nat)
  | tick (now : Nat)
  | invalidPdu (now transaction unit function exception : Nat)
  | invalidHeader
  | close
  | blocked

inductive ServerTransition : ServerState → ServerEvent → ServerState → Prop where
  | receive (s now q) (live : s.closed = false) (room : s.slots.length < s.limit)
      (fresh : s.nextName < 18446744073709551616)
      (valid : requestError 65536 q = none) :
      ServerTransition s (.receive now q)
        { s with slots := s.slots ++ [⟨s.nextName, q, deadline now s.timeout, .offered⟩],
                 nextName := s.nextName + 1 }
  | invalidPdu (s now transaction unit function exception)
      (live : s.closed = false) (room : s.slots.length < s.limit)
      (fresh : s.nextName < 18446744073709551616)
      (allowed : exception = 1 ∨ exception = 2 ∨ exception = 3) :
      ServerTransition s (.invalidPdu now transaction unit function exception)
        { s with slots := s.slots ++ [⟨s.nextName,
            ⟨transaction, unit, function, 0, 0, []⟩, deadline now s.timeout,
            .answered ⟨transaction, unit, exceptionFunction function, .exception exception⟩⟩],
                 nextName := s.nextName + 1 }
  | offer (s key) (live : s.closed = false) :
      ServerTransition s (.offer key) { s with slots := s.slots.map fun slot =>
        match slot.phase with
        | .offered => if slot.key = key then { slot with phase := .waiting } else slot
        | _ => slot }
  | answer (s key now r) :
      ServerTransition s (.answer key now r)
        { s with slots := s.slots.map (answer key now r) }
  | transmit (s key) (live : s.closed = false) :
      ServerTransition s (.transmit key) { s with slots := s.slots.filter fun slot =>
        match slot.phase with
        | .answered _ => slot.key != key
        | _ => true }
  | tick (s now) :
      ServerTransition s (.tick now) { s with slots := s.slots.map (expire now) }
  | invalidHeader (s) :
      ServerTransition s .invalidHeader { s with slots := [], closed := true }
  | close (s) :
      ServerTransition s .close { s with slots := [], closed := true }
  | blocked (s) : ServerTransition s .blocked s

-- Parser-dependent implementation refinement remains an explicit obligation.
def ClientRefinement {Implementation : Type} (rep : Implementation → ClientState)
    (step : Implementation → ClientEvent → Implementation → Prop) : Prop :=
  ∀ before event after, step before event after → ClientTransition (rep before) event (rep after)

def ServerRefinement {Implementation : Type} (rep : Implementation → ServerState)
    (step : Implementation → ServerEvent → Implementation → Prop) : Prop :=
  ∀ before event after, step before event after →
    ServerTransition (rep before) event (rep after)

def FramingRefinement {Implementation : Type} (rep : Implementation → ReceiveState)
    (step : Implementation → ReceiveEvent → Implementation → Prop) : Prop :=
  ∀ before event after, step before event after → ReceiveTransition (rep before) event (rep after)

end Spec
