import ModbusProtoSpec

/-! # Modbus application and connection behavior

State and rules across messages, using the protocol's wire types. Names
remain in `Modbus`; the source coverage table in `ModbusProtoSpec` names
the wire and behavior obligations of the pair.
-/

namespace Modbus

/-- A stream begins at object zero and continues at the Next Object Id
from the preceding response ([APP] 6.21). The client retains that response
for the same target and access code; individual access has no continuation. -/
def DevIdContinuation (previous : Option DevIdResponse) (code : ReadDevIdCode)
    (objectId : Nat) : Prop :=
  code = .specific ∨
    match previous with
    | none => objectId = 0
    | some r => r.code = code ∧ r.moreFollows = true ∧ objectId = r.nextObjectId


/-- The data a server holds. Each primary table maps a PDU address 0-65535 to
its item, or `none` where the device has no item ([APP] 4.3: "the protocol
allows individual selection of 65536 data items"; exception 02 "The data
address received in the query is not an allowable address"). Tables may
overlay one another ([APP] 4.3: "It is perfectly acceptable, and very
common, to regard all four tables as overlaying one another"); the device's
overlay is `Capabilities.overlay`, and a write changes only the written
items and the items overlaid on them (`Confined`). -/
structure DataModel where
  discreteInputs : Nat → Option Bool
  coils : Nat → Option Bool
  inputRegisters : Nat → Option Nat
  holdingRegisters : Nat → Option Nat
  /-- (file number, record number) to register ([APP] 6.14). -/
  fileRecords : Nat → Nat → Option Nat
  /-- FIFO pointer address to the queued data registers ([APP] 6.18). -/
  fifoQueues : Nat → Option (List Nat)
  /-- The eight Exception Status outputs ([APP] 6.7). -/
  exceptionStatus : Byte
  /-- The Report Server ID data field ([APP] 6.13). -/
  serverIdData : Bytes
  /-- Device identification objects by object id ([APP] 6.21). -/
  deviceObjects : Nat → Option Bytes
  conformity : ConformityLevel
  /-- A stable device-defined enumeration of identification objects.
  [APP] 6.21 specifies the first object and continuation, but does not
  require increasing numeric object identifiers. -/
  objectOrder : List Nat := List.range 256

/-- Invariants the documents put on the data. -/
structure DataModel.WellFormed (m : DataModel) : Prop where
  inputRegs : ∀ a v, m.inputRegisters a = some v → v < 65536
  holdingRegs : ∀ a v, m.holdingRegisters a = some v → v < 65536
  fileRegs : ∀ f r v, m.fileRecords f r = some v → v < 65536
  /-- "Each file contains 10000 records, addressed 0000 to 9999" and "File
  Number 0x0001 to 0xFFFF" ([APP] 6.14). -/
  fileRange : ∀ f r, (m.fileRecords f r).isSome → 1 ≤ f ∧ f ≤ 0xFFFF ∧ r ≤ 0x270F
  fifoRegs : ∀ p q, m.fifoQueues p = some q → ∀ v ∈ q, v < 65536
  /-- Server ID, then "Run Indicator Status 0x00 = OFF, 0xFF = ON", then
  additional data ([APP] 6.13). -/
  serverId : ∃ sid run add, sid ≠ [] ∧ (run = 0x00 ∨ run = 0xFF) ∧
    m.serverIdData = sid ++ [run] ++ add
  /-- Report Server ID has one unsegmented response ([APP] 6.13, 4.1). -/
  serverIdSize : 2 + m.serverIdData.length ≤ maxPduLength
  /-- "Basic Device Identification. All objects of this category are
  mandatory : VendorName, Product code, and revision number" ([APP] 6.21). -/
  basicObjects : ∀ i, i ≤ 2 → (m.deviceObjects i).isSome
  /-- Only defined ids: 0x00-0x06 and the private range 0x80-0xFF; "0x07 ...
  0x7F Reserved" ([APP] 6.21 object table). -/
  objectIds : ∀ i, (m.deviceObjects i).isSome → i ≤ 0xFF ∧ reservedObjectId i = false
  ascii : ∀ i v, i ≤ 0x06 → m.deviceObjects i = some v → ∀ b ∈ v, b.val < 0x80
  /-- "An object is indivisible, therefore any object must have a size
  consistent with the size of transaction response" ([APP] 6.21): one object
  fits a Read Device Identification response of at most 253 bytes, whose
  fixed fields (function code, MEI type, ReadDevId code, conformity level,
  More Follows, Next Object Id, Number Of Objects) and the object's id and
  length bytes take 9 bytes. -/
  objectSize : ∀ i v, m.deviceObjects i = some v → 9 + v.length ≤ maxPduLength
  conformityLevel : 1 ≤ m.conformity.level ∧ m.conformity.level ≤ 3
  objectLevel : ∀ i, (m.deviceObjects i).isSome → objCategory i ≤ m.conformity.level
  objectOrderDistinct : m.objectOrder.Nodup
  objectOrderComplete : ∀ i, (m.deviceObjects i).isSome → i ∈ m.objectOrder
  objectOrderStart : m.objectOrder.head? = some 0

/-- Serial-line communication state used by functions 07, 08, 11 and 12. -/
structure CommState where
  /-- "Listen Only Mode" ([APP] 6.8.1 sub-function 04). -/
  listenOnly : Bool
  /-- "a previously-issued program command is still being processed"
  ([APP] 6.9). -/
  busy : Bool
  /-- The communication event counter ([APP] 6.9). -/
  eventCounter : Nat
  /-- The 16-bit diagnostic register ([APP] 6.8.1 sub-function 02). -/
  diagnosticRegister : Nat
  /-- Counters returned by sub-functions 0B-12. -/
  counters : DiagCounter → Nat
  /-- The event log, most recent first, at most 64 bytes ([APP] 6.10). -/
  eventLog : List CommEvent
  /-- The ASCII end of message delimiter ([APP] 6.8.1 sub-function 03). -/
  asciiDelimiter : Byte
  /-- The overrun "error flag" that sub-function 14 resets ([APP] 6.8.1). -/
  overrunFlag : Bool

/-- An item of the primary tables ([APP] 4.3), or one of the eight Exception
Status outputs, which are output references of the device ([APP] 6.7: "the
Exception Output references are known") and so may be coils of its
overlay. -/
inductive Item where
  | coil (a : Nat)
  | discreteInput (a : Nat)
  | inputRegister (a : Nat)
  | holdingRegister (a : Nat)
  | exceptionOutput (i : Nat)
  deriving DecidableEq, Repr

/-- What a device implements. "Function code supported" in [APP] figures
11-30. -/
structure Capabilities where
  supportsFunction : Nat → Bool
  supportsDiag : DiagSub → Bool
  supportsMei : Nat → Bool
  /-- The device's overlay of its tables ([APP] 4.3): `overlay i j` when
  writing item `i` may change item `j`. How `j` changes is device defined. -/
  overlay : Item → Item → Prop
  /-- A gateway may answer 0A or 0B ([APP] 7). -/
  isGateway : Bool
  /-- The "poll commands" of [APP] 6.9 (not defined by the documents). -/
  isPoll : Request → Bool
  /-- The "programming commands" of [APP] 7, codes 05 and 06 (not defined by
  the documents). No function of [APP] 6 lists 05 in its Error row, so only
  a user-defined function can be one (`Request.raises`). -/
  isProgram : Request → Bool
  /-- The bit of the device-defined diagnostic register ([APP] 6.8.1
  sub-function 02) that shows the overrun error flag, if the device keeps
  the flag there. -/
  overrunFlagBit : Option (Fin 16)
  /-- "The maximum number of simultaneous MODBUS requests the server can
  accept ... is called "NumberMaxOfSeverTransaction" and must be described
  as one of the MODBUS server features" ([TCP] 4.4.2.1). -/
  maxServerTransactions : Nat

/-- "It may have a value from 1 to 16 depending on the device capabilities"
([TCP] 4.4.2.1). -/
structure Capabilities.WellFormed (c : Capabilities) : Prop where
  maxServerTransactions : 1 ≤ c.maxServerTransactions ∧ c.maxServerTransactions ≤ 16

structure Server where
  caps : Capabilities
  data : DataModel
  comm : CommState
  /-- The MODBUS transactions held by other requests the server is serving
  at the same time ([TCP] 4.4.2.1: "The MODBUS server can accept to serve
  simultaneously several MODBUS requests"). Each holds one from its
  instantiation ([TCP] figure 16 "Instantiate a MB Transaction") to its
  response; see `TransactionInstantiated` and `TransactionReleased`. -/
  openTransactions : Nat
  /-- The function codes the server is at present "in the wrong state to
  process a request of this type, for example because it is unconfigured
  and is being asked to return register values" ([APP] 7, exception 01).
  Which states these are is device defined; the device's own logic changes
  it (`LocalStep`). -/
  wrongStateFor : Nat → Bool

/-- The items `start, start+1, ..., start+qty-1` of a table, if all exist. -/
def readRange {α : Type} (t : Nat → Option α) (start qty : Nat) : Option (List α) :=
  (List.range qty).mapM fun i => t (start + i)

/-- Every item of `start .. start+qty-1` exists. An address range ends at
65535 ([APP] 4.4: "In a MODBUS PDU each data is addressed from 0 to
65535"). This is "Starting Address == OK AND Starting Address + Quantity ==
OK" ([APP] figures 11-14, 21, 22, 27). -/
def RangeExists {α : Type} (t : Nat → Option α) (start qty : Nat) : Prop :=
  start + qty ≤ 65536 ∧ ∀ i, i < qty → (t (start + i)).isSome

/-- After a write, item `start + i` holds `vals[i]`. -/
def Written {α : Type} (t : Nat → Option α) (start : Nat) (vals : List α) : Prop :=
  ∀ i, i < vals.length → t (start + i) = vals[i]?

/-- The sub-request checks of [APP] figures 24 and 25: "Reference Type == OK
AND File Number == OK AND Record number == OK AND Starting Address +
Register length == OK", with exception 02. -/
def FileSubOk (m : DataModel) (refType : Byte) (file recNo len : Nat) : Prop :=
  refType.val = 6 ∧ 1 ≤ file ∧ file ≤ 0xFFFF ∧ recNo ≤ 0x270F ∧ recNo + len ≤ 10000 ∧
  ∀ i, i < len → (m.fileRecords file (recNo + i)).isSome

/-- Exception 02 checks ([APP] figures 11-30). -/
def AddressOk (m : DataModel) : Request → Prop
  | .readCoils a q => RangeExists m.coils a q
  | .readDiscreteInputs a q => RangeExists m.discreteInputs a q
  | .readHoldingRegisters a q => RangeExists m.holdingRegisters a q
  | .readInputRegisters a q => RangeExists m.inputRegisters a q
  | .writeSingleCoil a _ => (m.coils a).isSome
  | .writeSingleRegister a _ => (m.holdingRegisters a).isSome
  | .writeMultipleCoils a vs => RangeExists m.coils a vs.length
  | .writeMultipleRegisters a vs => RangeExists m.holdingRegisters a vs.length
  | .readFileRecord subs =>
      ∀ s ∈ subs, FileSubOk m s.refType s.fileNumber s.recordNumber s.recordLength
  | .writeFileRecord subs =>
      ∀ s ∈ subs, FileSubOk m s.refType s.fileNumber s.recordNumber s.data.length
  | .maskWriteRegister a _ _ => (m.holdingRegisters a).isSome
  | .readWriteMultipleRegisters rs rq ws vs =>
      RangeExists m.holdingRegisters rs rq ∧ RangeExists m.holdingRegisters ws vs.length
  | .readFifoQueue p => (m.fifoQueues p).isSome
  -- "if the Object Id doesn't match to any known object, the server returns an
  -- exception response with exception code = 02" (individual access only)
  | .readDeviceIdentification .specific o => (m.deviceObjects o).isSome
  | _ => True

/-- Exception 03 checks that need the server ([APP] 6.18 "If the queue count
exceeds 31, an exception response is returned with an error code of 03";
6.21 individual access on a device whose conformity level is stream access
only: the Read Device ID code is illegal for it). -/
def ValueOk (m : DataModel) : Request → Prop
  | .readFifoQueue p => ∀ q, m.fifoQueues p = some q → q.length ≤ 31
  | .readDeviceIdentification .specific _ => m.conformity.individual = true
  | _ => True

/-- A sub-function or MEI type the device does not support: "Function code
supported AND Subfunction code supported" ([APP] figure 18), exception 01. -/
def SubUnsupported (c : Capabilities) : Request → Prop
  | .diagnostics d => c.supportsDiag d.sub = false
  | .canopenGeneralReference _ => c.supportsMei 0x0D = false
  | .readDeviceIdentification .. => c.supportsMei 0x0E = false
  | _ => False

/-- The objects a stream access returns, in the device's enumeration,
beginning at the requested object and restricted to the effective
identification category ([APP] 6.21). -/
def streamObjects (m : DataModel) (eff start : Nat) : List (Nat × Bytes) :=
  let objects := m.objectOrder.filterMap fun id =>
    if objCategory id ≤ eff then (m.deviceObjects id).map (id, ·) else none
  objects.dropWhile (fun o => o.1 != start)

/-- Read Device Identification, when the checks passed ([APP] 6.21). -/
def DevIdExecutes (m : DataModel) (code : ReadDevIdCode) (obj : Nat) (r : DevIdResponse) : Prop :=
  match code with
  | .specific =>
      ∃ v, m.deviceObjects obj = some v ∧
        r = { code := .specific, conformity := m.conformity.toNat, moreFollows := false,
              nextObjectId := 0, objects := [(obj, v)] }
  | _ =>
      -- "If the server device is asked for a description level higher that its
      -- conformity level, It must respond in accordance with its actual
      -- conformity level."
      let eff := min code.level m.conformity.level
      -- "If the Object Id does not match any known object, the server responds
      -- as if object 0 were pointed out (restart at the beginning)."
      let known := objCategory obj ≤ eff ∧ (m.deviceObjects obj).isSome
      let start := if known then obj else 0
      let all := streamObjects m eff start
      -- "In case of a response that does not fit into a single response,
      -- several transactions (request/response) must be done"; figure 30
      -- "Segmentation required -> NO -> More follows = 00". The server sends
      -- `k` objects: all of them when they fit, otherwise a non-empty prefix
      -- that fits (objects are indivisible). More Follows and Next Object Id
      -- follow.
      ∃ k, k ≤ all.length ∧ devIdResponseSize (all.take k) ≤ maxPduLength ∧
        (devIdResponseSize all ≤ maxPduLength → k = all.length) ∧
        (all ≠ [] → 1 ≤ k) ∧
        r ={ code := code, conformity := m.conformity.toNat,
              moreFollows := decide (k < all.length),
              nextObjectId := if k < all.length then ((all[k]?).map Prod.fst).getD 0 else 0,
              objects := all.take k }

/-- A two-byte counter after adding `d` ("incremented", [APP] 6.8.1, 6.9).
Past 65535 it may wrap or stay at 65535: the documents do not say. -/
def Bump16 (old d new : Nat) : Prop :=
  new = (old + d) % 65536 ∨ new = min (old + d) 65535

/-- "Each new byte flushes the oldest byte from the field"; "Byte 0 is the
most recent event"; "0-64 bytes" ([APP] 6.10). -/
def pushEvent (e : CommEvent) (log : List CommEvent) : List CommEvent :=
  (e :: log).take 64

/-- The Receive Event a server stores "when a query message is received ...
before the remote device processes the message" ([APP] 6.10). On TCP no
message is a broadcast (a directly connected server is addressed by its IP
address, [TCP] 4.4.1.2) and the serial-line conditions Communication Error
and Character Overrun do not occur, so only bit 5, "Currently in Listen Only
Mode", varies. -/
def receiveEvent (s : Server) : CommEvent :=
  .receive false false s.comm.listenOnly false

/-- Effects of Restart Communications Option on the mode, the event counter,
the delimiter and the busy status ([APP] 6.8.1 sub-function 01): the port
leaves Listen Only Mode ("This function is the only one that brings the port
out of Listen Only Mode"); "all of its communications event counters are
cleared" (the event counter is reset, [APP] 6.9, and may then count the
restart message itself); the port is initialized, so the delimiter stays or
returns to its default LF; a program command still being processed is not a
communications counter, so the busy status stays. The power-up confidence
tests may set the device-defined diagnostic register, which is left free.
The Diagnostics counters and the event log are in `CounterStep` and
`LogStep`. -/
def RestartComm (s s' : Server) : Prop :=
  s'.comm.listenOnly = false ∧
  (s'.comm.eventCounter = 0 ∨ s'.comm.eventCounter = 1) ∧
  (s'.comm.asciiDelimiter = s.comm.asciiDelimiter ∨ s'.comm.asciiDelimiter = 0x0A) ∧
  s'.comm.busy = s.comm.busy ∧
  -- the port is initialized: whether that resets the overrun flag is not said
  (s'.comm.overrunFlag = s.comm.overrunFlag ∨ s'.comm.overrunFlag = false)

/-- The diagnostic register with bit `i` cleared. -/
def clearBit16 (r : Nat) (i : Fin 16) : Nat :=
  if r / 2 ^ i.val % 2 = 1 then r - 2 ^ i.val else r

/-- The diagnostic register after Clear Overrun Counter and Flag: the bit
that shows the flag, if the device keeps one, is cleared; the rest stays
([APP] 6.8.1 sub-function 14). -/
def overrunClearedRegister (c : Capabilities) (r : Nat) : Nat :=
  match c.overrunFlagBit with
  | none => r
  | some i => clearBit16 r i

/-- The items a request writes ([APP] 6.5, 6.6, 6.11, 6.12, 6.16, 6.17). -/
def Request.targets : Request → Item → Prop
  | .writeSingleCoil a _, i => i = .coil a
  | .writeSingleRegister a _, i => i = .holdingRegister a
  | .writeMultipleCoils a vs, i => ∃ k, k < vs.length ∧ i = .coil (a + k)
  | .writeMultipleRegisters a vs, i => ∃ k, k < vs.length ∧ i = .holdingRegister (a + k)
  | .maskWriteRegister a _ _, i => i = .holdingRegister a
  | .readWriteMultipleRegisters _ _ ws vs, i =>
      ∃ k, k < vs.length ∧ i = .holdingRegister (ws + k)
  | _, _ => False

/-- The file records a request writes ([APP] 6.15). -/
def Request.fileTargets : Request → Nat → Nat → Prop
  | .writeFileRecord subs, f, r =>
      ∃ sb ∈ subs, sb.fileNumber = f ∧ sb.recordNumber ≤ r ∧ r < sb.recordNumber + sb.data.length
  | _, _, _ => False

/-- The items a request may change: those it writes and those the device
overlays on them ([APP] 4.3). -/
def Reach (c : Capabilities) (req : Request) (j : Item) : Prop :=
  req.targets j ∨ ∃ t, req.targets t ∧ c.overlay t j

/-- The frame rule. The overlay of [APP] 4.3 is "between the four primary
tables" only; a request changes no item outside its reach, no file record it
does not write, and nothing else of the data: not the FIFO queues ("does not
clear them", [APP] 6.18), the Report Server ID data, the identification
objects or the conformity level (device properties, [APP] 6.13, 6.21). The
set of items that exist does not change. -/
def Confined (c : Capabilities) (req : Request) (m m' : DataModel) : Prop :=
  (∀ a, (m'.coils a).isSome = (m.coils a).isSome) ∧
  (∀ a, (m'.discreteInputs a).isSome = (m.discreteInputs a).isSome) ∧
  (∀ a, (m'.inputRegisters a).isSome = (m.inputRegisters a).isSome) ∧
  (∀ a, (m'.holdingRegisters a).isSome = (m.holdingRegisters a).isSome) ∧
  (∀ f r, (m'.fileRecords f r).isSome = (m.fileRecords f r).isSome) ∧
  (∀ a, ¬ Reach c req (.coil a) → m'.coils a = m.coils a) ∧
  (∀ a, ¬ Reach c req (.discreteInput a) → m'.discreteInputs a = m.discreteInputs a) ∧
  (∀ a, ¬ Reach c req (.inputRegister a) → m'.inputRegisters a = m.inputRegisters a) ∧
  (∀ a, ¬ Reach c req (.holdingRegister a) → m'.holdingRegisters a = m.holdingRegisters a) ∧
  (∀ i, i < 8 → ¬ Reach c req (.exceptionOutput i) →
     bitOf m'.exceptionStatus i = bitOf m.exceptionStatus i) ∧
  (∀ f r, ¬ req.fileTargets f r → m'.fileRecords f r = m.fileRecords f r) ∧
  m'.fifoQueues = m.fifoQueues ∧ m'.serverIdData = m.serverIdData ∧
  m'.deviceObjects = m.deviceObjects ∧ m'.conformity = m.conformity ∧
  m'.objectOrder = m.objectOrder

/-- The meaning of each request on success: the data after and the normal
response ([APP] 6). Reads leave the data unchanged; "The function reads the
queue contents, but does not clear them" ([APP] 6.18); Diagnostics "User
logic, like discrete and registers, is not accessed" ([APP] 6.8). Writes
are `Confined`. -/
def Executes (s : Server) (req : Request) (s' : Server) (r : NormalResponse) : Prop :=
  let m := s.data
  let framed := Confined s.caps req m s'.data
  match req with
  | .readCoils a q =>
      s'.data = m ∧ ∃ bs, readRange m.coils a q = some bs ∧ r = .readCoils bs
  | .readDiscreteInputs a q =>
      s'.data = m ∧ ∃ bs, readRange m.discreteInputs a q = some bs ∧ r = .readDiscreteInputs bs
  | .readHoldingRegisters a q =>
      s'.data = m ∧ ∃ vs, readRange m.holdingRegisters a q = some vs ∧ r = .readHoldingRegisters vs
  | .readInputRegisters a q =>
      s'.data = m ∧ ∃ vs, readRange m.inputRegisters a q = some vs ∧ r = .readInputRegisters vs
  -- "The normal response is an echo of the request, returned after the coil
  -- state has been written."
  | .writeSingleCoil a on =>
      s'.data.coils a = some on ∧ framed ∧ r = .writeSingleCoil a on
  | .writeSingleRegister a v =>
      s'.data.holdingRegisters a = some v ∧ framed ∧ r = .writeSingleRegister a v
  | .readExceptionStatus => s'.data = m ∧ r = .readExceptionStatus m.exceptionStatus
  | .diagnostics d =>
      s'.data = m ∧
      match d with
      | .returnQueryData x => r = .diagnostics (.returnQueryData x)
      | .restartCommunications cl => r = .diagnostics (.restartCommunications cl)
      | .returnDiagnosticRegister =>
          r = .diagnostics (.diagnosticRegister s.comm.diagnosticRegister)
      | .changeAsciiInputDelimiter c => r = .diagnostics (.changeAsciiInputDelimiter c)
      | .forceListenOnly => False
      | .clearCountersAndDiagnosticRegister => r = .diagnostics .clearCountersAndDiagnosticRegister
      -- The count "since its last restart, clear counters operation, or
      -- power-up", with or without the current message.
      | .counter c =>
          ∃ v, (v = s.comm.counters c ∨ v = s'.comm.counters c) ∧ r = .diagnostics (.counter c v)
      | .clearOverrunCounterAndFlag => r = .diagnostics .clearOverrunCounterAndFlag
  | .getCommEventCounter =>
      s'.data = m ∧ r = .getCommEventCounter s.comm.busy s.comm.eventCounter
  -- "The message counter ... is identical to that returned by the Diagnostic
  -- function (code 08), sub-function Return Bus Message Count". The log holds
  -- this request's own Receive Event, "stored before the remote device
  -- processes the message" ([APP] 6.10).
  | .getCommEventLog =>
      s'.data = m ∧ ∃ mc,
        (mc = s.comm.counters .busMessage ∨ mc = s'.comm.counters .busMessage) ∧
        r = .getCommEventLog s.comm.busy s.comm.eventCounter mc
              (pushEvent (receiveEvent s) s.comm.eventLog)
  | .writeMultipleCoils a vs =>
      Written s'.data.coils a vs ∧ framed ∧ r = .writeMultipleCoils a vs.length
  | .writeMultipleRegisters a vs =>
      Written s'.data.holdingRegisters a vs ∧ framed ∧ r = .writeMultipleRegisters a vs.length
  | .reportServerId => s'.data = m ∧ r = .reportServerId m.serverIdData
  | .readFileRecord subs =>
      s'.data = m ∧ ∃ gs,
        subs.mapM (fun sb => readRange (m.fileRecords sb.fileNumber) sb.recordNumber sb.recordLength)
          = some gs ∧ r = .readFileRecord gs
  -- Each written record holds a value some sub-request wrote there.
  | .writeFileRecord subs =>
      (∀ sb ∈ subs, ∀ i, i < sb.data.length →
         ∃ sb' ∈ subs, ∃ j, sb'.fileNumber = sb.fileNumber ∧
           sb'.recordNumber + j = sb.recordNumber + i ∧
           s'.data.fileRecords sb.fileNumber (sb.recordNumber + i) = sb'.data[j]?) ∧
      framed ∧ r = .writeFileRecord subs
  -- "Result = (Current Contents AND And_Mask) OR (Or_Mask AND (NOT And_Mask))"
  | .maskWriteRegister a n o =>
      (∃ cur, m.holdingRegisters a = some cur ∧
        s'.data.holdingRegisters a = some ((cur &&& n) ||| (o &&& (0xFFFF - n)))) ∧
      framed ∧ r = .maskWriteRegister a n o
  -- "The write operation is performed before the read."
  | .readWriteMultipleRegisters rs rq ws vs =>
      Written s'.data.holdingRegisters ws vs ∧ framed ∧
      ∃ out, readRange s'.data.holdingRegisters rs rq = some out ∧
        r = .readWriteMultipleRegisters out
  | .readFifoQueue p =>
      s'.data = m ∧ ∃ q, m.fifoQueues p = some q ∧ r = .readFifoQueue q
  | .readDeviceIdentification code o =>
      s'.data = m ∧ ∃ dr, DevIdExecutes m code o dr ∧ r = .readDeviceIdentification dr
  -- Content defined outside the sources (CiA, user-defined, reserved).
  | .canopenGeneralReference _ => True
  | .other _ _ => True

/-- "The device's event counter is incremented once for each successful
message completion. It is not incremented for exception responses, poll
commands, or fetch event counter commands" ([APP] 6.9). Get Comm Event Log
may or may not be one of the "fetch event counter commands". -/
def EventCounterRule (s : Server) (req : Request) (s' : Server) : Prop :=
  let same := s'.comm.eventCounter = s.comm.eventCounter
  let bump := Bump16 s.comm.eventCounter 1 s'.comm.eventCounter
  match req with
  | .getCommEventCounter => same
  | .getCommEventLog => same ∨ bump
  | _ => if s.caps.isPoll req then same else bump

/-- The mode, busy status, diagnostic register, delimiter and event counter
after a request that executed without exception. Only Restart
Communications, Clear Counters and Diagnostic Register ("The goal is to
clear all counters and the diagnostic register"; the event counter "can be
reset" by it, [APP] 6.9), Change ASCII Input Delimiter and Force Listen
Only Mode change them beyond the event counter rule; Clear Overrun Counter
and Flag ("reset the error flag") resets the overrun flag and the register
bit that shows it. -/
def CommEffect (s : Server) (req : Request) (s' : Server) : Prop :=
  let keepFlag := s'.comm.overrunFlag = s.comm.overrunFlag
  let keepBusyReg :=
    s'.comm.busy = s.comm.busy ∧ s'.comm.diagnosticRegister = s.comm.diagnosticRegister
  match req with
  | .diagnostics (.restartCommunications _) => RestartComm s s'
  | .diagnostics .clearCountersAndDiagnosticRegister =>
      s'.comm.listenOnly = s.comm.listenOnly ∧ s'.comm.busy = s.comm.busy ∧
      s'.comm.asciiDelimiter = s.comm.asciiDelimiter ∧ s'.comm.diagnosticRegister = 0 ∧
      (s'.comm.eventCounter = 0 ∨ s'.comm.eventCounter = 1) ∧
      (if s.caps.overrunFlagBit.isSome then s'.comm.overrunFlag = false else keepFlag)
  | .diagnostics .clearOverrunCounterAndFlag =>
      s'.comm.listenOnly = s.comm.listenOnly ∧ s'.comm.busy = s.comm.busy ∧
      s'.comm.diagnosticRegister = overrunClearedRegister s.caps s.comm.diagnosticRegister ∧
      s'.comm.overrunFlag = false ∧
      s'.comm.asciiDelimiter = s.comm.asciiDelimiter ∧ EventCounterRule s req s'
  | .diagnostics (.changeAsciiInputDelimiter c) =>
      s'.comm.listenOnly = s.comm.listenOnly ∧ keepBusyReg ∧ s'.comm.asciiDelimiter = c ∧
      keepFlag ∧ EventCounterRule s req s'
  | .diagnostics .forceListenOnly =>
      s'.comm.listenOnly = true ∧ keepBusyReg ∧ s'.comm.asciiDelimiter = s.comm.asciiDelimiter ∧
      keepFlag ∧ EventCounterRule s req s'
  | _ =>
      s'.comm.listenOnly = s.comm.listenOnly ∧ keepBusyReg ∧
      s'.comm.asciiDelimiter = s.comm.asciiDelimiter ∧ keepFlag ∧ EventCounterRule s req s'

/-- The outcome of a request. -/
inductive Outcome where
  | normal (r : NormalResponse)
  | exception (c : ExceptionCode)
  /-- No response is sent. -/
  | silent

def Outcome.isSilent : Outcome → Bool
  | .silent => true
  | _ => false

def Outcome.isException : Outcome → Bool
  | .exception _ => true
  | _ => false

/-- The outcome is an exception response with one of `codes`. -/
def Outcome.exceptionIn (out : Outcome) (codes : List ExceptionCode) : Bool :=
  match out with
  | .exception c => decide (c ∈ codes)
  | _ => false

/-- No action was taken: the data, the mode, the busy status, the event
counter ("not incremented for exception responses"), the diagnostic register,
the delimiter and the overrun flag are unchanged. -/
def NoAction (s s' : Server) : Prop :=
  s'.data = s.data ∧ s'.comm.listenOnly = s.comm.listenOnly ∧ s'.comm.busy = s.comm.busy ∧
  s'.comm.eventCounter = s.comm.eventCounter ∧
  s'.comm.diagnosticRegister = s.comm.diagnosticRegister ∧
  s'.comm.asciiDelimiter = s.comm.asciiDelimiter ∧
  s'.comm.overrunFlag = s.comm.overrunFlag

/-- The exception a decode error calls for, for a PDU with function code
`fc`. -/
def RaisesFor (c : Capabilities) (fc : Nat) : RequestError → ExceptionCode → Prop
  | .addressOutOfRange, x => x = .illegalDataAddress
  | .unassignedFunctionCode, x => x = .illegalFunction
  | .reservedFunctionCode, x => x = .illegalFunction
  | .invalidFunctionCode _, x => x = .illegalFunction
  | .reservedSubfunction, x => x = .illegalFunction
  | .reservedMeiType, x => x = .illegalFunction
  -- figure 18: sub-function support is checked before the data value
  | .illegalDiagnosticData sub, x =>
      x = (if c.supportsDiag sub then .illegalDataValue else .illegalFunction)
  -- figure 30: "Function code supported" (here MEI type 14, as in figure 18
  -- for a sub-function) is checked before the Read Device ID code
  | .illegalReadDevIdCode, x =>
      x = (if c.supportsMei 0x0E then .illegalDataValue else .illegalFunction)
  | .devIdLengthMismatch, x =>
      x = (if c.supportsMei 0x0E then .illegalDataValue else .illegalFunction)
  | .responseTooLong, x => x = .illegalDataAddress ∨ x = .illegalDataValue
  -- "the implied length is incorrect" is 03 ([APP] 7). The Error rows of
  -- Read Exception Status, Get Comm Event Counter, Get Comm Event Log and
  -- Report Server ID list only 01 and 04 ([APP] 6.7, 6.9, 6.10, 6.13), and
  -- their diagrams have no value check: a request of theirs with data
  -- after the function code gets a code of its row.
  | .lengthMismatch, x =>
      if .illegalDataValue ∈ functionExceptions fc then x = .illegalDataValue
      else x ∈ functionExceptions fc
  | .empty, _ => False
  | .pduTooLong, _ => False
  | _, x => x = .illegalDataValue

/-- Errors that get no response: an empty or over-long PDU fails the MBAP
check and is discarded ([TCP] figure 16). Every other error is answered:
an invalid function code gets 01 ([TCP] 4.4.2.2). -/
def RequestError.unanswered : RequestError → Bool
  | .empty | .pduTooLong => true
  | _ => false

/-- Execution, after every check passed ([APP] figure 9 "Execute MB
function", "ExceptionCode = 4, 5, 6"; 08 for function codes 20 and 21,
[APP] 7). A function of [APP] 6 ends in a code of its Error row or in 06;
05 goes with a programming command, which only a user-defined function can
be (`Request.raises`). -/
def ExecStep (s : Server) (req : Request) (s' : Server) (out : Outcome) : Prop :=
  -- a partly done Clear Overrun Counter and Flag may have reset the flag
  let keep := s'.comm.listenOnly = s.comm.listenOnly ∧
    s'.comm.eventCounter = s.comm.eventCounter ∧ s'.comm.asciiDelimiter = s.comm.asciiDelimiter ∧
    (s'.comm.overrunFlag = s.comm.overrunFlag ∨
     (req = .diagnostics .clearOverrunCounterAndFlag ∧ s'.comm.overrunFlag = false))
  let failure :=
    -- 04 "An unrecoverable error occurred while the server was attempting to
    -- perform the requested action": the action may be partly done, and the
    -- device-defined diagnostic register may record the error.
    (out = .exception .serverDeviceFailure ∧ Confined s.caps req s.data s'.data ∧ keep ∧
       s'.comm.busy = s.comm.busy) ∨
    -- 06 "The server is engaged in processing a long-duration program command"
    (out = .exception .serverDeviceBusy ∧ s.comm.busy = true ∧ NoAction s s') ∨
    -- 08 "the extended file area failed to pass a consistency check"
    (req.usesFileExceptions = true ∧ out = .exception .memoryParityError ∧
       Confined s.caps req s.data s'.data ∧ keep ∧ s'.comm.busy = s.comm.busy)
  match req with
  -- User-defined and CANopen request content is outside the sources. The
  -- response envelope and exception scope still apply.
  | .other _ _ | .canopenGeneralReference _ =>
      s'.comm.listenOnly = s.comm.listenOnly ∧ s'.comm.asciiDelimiter = s.comm.asciiDelimiter ∧
      s'.comm.overrunFlag = s.comm.overrunFlag ∧
      (match out with
       | .normal r =>
           (∃ pdu, EncodesResponse req (.normal r) pdu) ∧ EventCounterRule s req s'
       | .exception .memoryParityError => False
       | .exception .gatewayPathUnavailable | .exception .gatewayTargetDeviceFailedToRespond =>
           s.caps.isGateway = true ∧ s'.comm.eventCounter = s.comm.eventCounter
       -- 05 "Specialized use in conjunction with programming commands. The
       -- server has accepted the request and is processing it, but a long
       -- duration of time will be required to do so": the request is such a
       -- command, its function has no Error row that leaves 05 out, and a
       -- command is now being processed ([APP] 6.9 busy).
       | .exception .acknowledge =>
           s.caps.isProgram req = true ∧ req.raises .acknowledge = true ∧
           s'.comm.busy = true ∧ s'.comm.eventCounter = s.comm.eventCounter
       -- 06 "The server is engaged in processing a long-duration program
       -- command."
       | .exception .serverDeviceBusy =>
           s.comm.busy = true ∧ s'.comm.eventCounter = s.comm.eventCounter
       -- 01-04: a code of the function's Error row, if it has one
       -- ([APP] 6.19 for function 43).
       | .exception x => req.raises x = true ∧ s'.comm.eventCounter = s.comm.eventCounter
       | .silent => s'.comm.eventCounter = s.comm.eventCounter)
  | _ =>
      (∃ r, out = .normal r ∧ Executes s req s' r ∧ CommEffect s req s' ∧
         ∃ pdu, EncodesResponse req (.normal r) pdu) ∨
      -- "Forces the addressed remote device to its Listen Only Mode ... No
      -- response is returned."
      (req = .diagnostics .forceListenOnly ∧ out = .silent ∧ s'.data = s.data ∧
         CommEffect s req s') ∨
      failure

/-- A decoded request, in the order of the [APP] state diagrams: sub-function
support (01), data address (02), data value (03), execution. -/
def RequestStep (s : Server) (req : Request) (s' : Server) (out : Outcome) : Prop :=
  (SubUnsupported s.caps req ∧ out = .exception .illegalFunction ∧ NoAction s s') ∨
  (¬ SubUnsupported s.caps req ∧ ¬ AddressOk s.data req ∧
     out = .exception .illegalDataAddress ∧ NoAction s s') ∨
  (¬ SubUnsupported s.caps req ∧ AddressOk s.data req ∧ ¬ ValueOk s.data req ∧
     out = .exception .illegalDataValue ∧ NoAction s s') ∨
  (¬ SubUnsupported s.caps req ∧ AddressOk s.data req ∧ ValueOk s.data req ∧
     ExecStep s req s' out)

/-- A request PDU outside Listen Only Mode ([APP] figure 9: "Validate function
code" first; [TCP] 4.4.2.2: "The function code is first controlled : in case
of invalidity a MODBUS exception response is built (Exception code 1 :
Invalid function)"). Function code 0 or 128-255 is invalid ([APP] 4.1)
and gets 01. A
supported function code also gets 01 while the server is in the wrong state
for it ([APP] 7: "It could also indicate that the server is in the wrong
state to process a request of this type"). An empty or over-long PDU cannot
pass the MBAP check ([TCP] figure 16) and gets no response. -/
def RegularStep (s : Server) (pdu : Bytes) (s' : Server) (out : Outcome) : Prop :=
  match pdu with
  | [] => out = .silent ∧ NoAction s s'
  | fcb :: _ =>
    let fc := fcb.val
    if pdu.length > maxPduLength then out = .silent ∧ NoAction s s'
    else if fc = 0 then out = .exception .illegalFunction ∧ NoAction s s'
    else if 0x80 ≤ fc then out = .exception .illegalFunction ∧ NoAction s s'
    else if s.caps.supportsFunction fc = false ∨ s.wrongStateFor fc = true then
      out = .exception .illegalFunction ∧ NoAction s s'
    else
      match decodeRequest pdu with
      | .error e =>
          NoAction s s' ∧
          (if e.unanswered then out = .silent
           else ∃ x, RaisesFor s.caps fc e x ∧ out = .exception x)
      | .ok req => RequestStep s req s' out

/-- Listen Only Mode: "any MODBUS messages addressed to it or broadcast are
monitored, but no actions will be taken and no responses will be sent. The
only function that will be processed after the mode is entered will be the
Restart Communications Option function" ([APP] 6.8.1), which, from Listen
Only Mode, returns no response either. -/
def ListenOnlyStep (s : Server) (pdu : Bytes) (s' : Server) (out : Outcome) : Prop :=
  out = .silent ∧
  match decodeRequest pdu with
  | .ok (.diagnostics (.restartCommunications _)) =>
      if s.caps.supportsFunction 8 = true ∧ s.caps.supportsDiag .restartCommunications = true
      then s'.data = s.data ∧ RestartComm s s'
      else NoAction s s'
  | _ => NoAction s s'

/-! ### Diagnostics counters and the Comm Event Log, for every message -/

/-- The PDU was a Restart Communications Option that took effect: it was
answered normally, or it brought the port out of Listen Only Mode
([APP] 6.8.1 sub-function 01). -/
def Restarted (s : Server) (pdu : Bytes) (out : Outcome) (s' : Server) (cl : Bool) : Prop :=
  decodeRequest pdu = .ok (.diagnostics (.restartCommunications cl)) ∧
  (out = .normal (.diagnostics (.restartCommunications cl)) ∨
   (s.comm.listenOnly = true ∧ s'.comm.listenOnly = false))

/-- The message entered Listen Only Mode ([APP] 6.8.1 sub-function 04). -/
def Entered (s s' : Server) : Prop :=
  s.comm.listenOnly = false ∧ s'.comm.listenOnly = true

/-- The counters of sub-functions 0B-12 were cleared: by a restart ("all of
its communications event counters are cleared") or by Clear Counters and
Diagnostic Register ("clear all counters"); the character overrun counter
also by Clear Overrun Counter and Flag ([APP] 6.8.1). -/
def CounterCleared (s : Server) (pdu : Bytes) (out : Outcome) (s' : Server) (c : DiagCounter) :
    Prop :=
  (∃ cl, Restarted s pdu out s' cl) ∨
  (decodeRequest pdu = .ok (.diagnostics .clearCountersAndDiagnosticRegister) ∧
     out = .normal (.diagnostics .clearCountersAndDiagnosticRegister)) ∨
  (c = .busCharacterOverrun ∧
     decodeRequest pdu = .ok (.diagnostics .clearOverrunCounterAndFlag) ∧
     out = .normal (.diagnostics .clearOverrunCounterAndFlag))

/-- What one message adds to each counter ([APP] 6.8.1):
* 0B "messages that the remote device has detected": every message;
* 0C "CRC errors", 12 character overruns: serial-line conditions that do not
  occur on TCP, where the PDU arrives whole;
* 0D "MODBUS exception responses returned";
* 0E "messages ... that the remote device has processed": every answered
  message, Force Listen Only Mode and a restart out of Listen Only Mode;
  whether other unanswered messages count is not said;
* 0F messages "for which it has returned no response";
* 10 "Negative Acknowledge (NAK) exception" responses: code 07 is not in
  the [APP] 7 table, and a server sends only those codes;
* 11 "Server Device Busy exception" responses. -/
def CountDelta (s : Server) (pdu : Bytes) (out : Outcome) (s' : Server) :
    DiagCounter → Nat → Prop
  | .busMessage, d => d = 1
  | .busCommunicationError, d => d = 0
  | .busExceptionError, d => d = if out.isException then 1 else 0
  | .serverMessage, d =>
      if out.isSilent then
        ((Entered s s' ∨ ∃ cl, Restarted s pdu out s' cl) → d = 1) ∧ (d = 0 ∨ d = 1)
      else d = 1
  | .serverNoResponse, d => d = if out.isSilent then 1 else 0
  | .serverNak, d => d = 0
  | .serverBusy, d => d = if out.exceptionIn [.serverDeviceBusy] then 1 else 0
  | .busCharacterOverrun, d => d = 0

/-- Each counter after a message: incremented by its delta, or, when the
message cleared it, zero or the message's own delta. -/
def CounterStep (s : Server) (pdu : Bytes) (out : Outcome) (s' : Server) : Prop :=
  ∀ c, ∃ d, CountDelta s pdu out s' c d ∧
    ((CounterCleared s pdu out s' c ∧ (s'.comm.counters c = 0 ∨ s'.comm.counters c = d)) ∨
     (¬ CounterCleared s pdu out s' c ∧ Bump16 (s.comm.counters c) d (s'.comm.counters c)))

/-- The Send Event a server stores "when it finishes processing a request
message ... if the remote device returned a normal or exception response, or
no response" ([APP] 6.10): bit 0 for exception codes 1-3, bit 1 for 4, bit 2
for 5-6, bit 3 for 7 (never sent), bit 4 "Write Timeout Error Occurred" (a
device condition the documents do not define further), bit 5 the Listen Only
Mode at the moment the byte is stored (before or after the message changed
the mode). -/
def SendEventOk (s s' : Server) (out : Outcome) (e : CommEvent) : Prop :=
  ∃ writeTimeout lo, (lo = s.comm.listenOnly ∨ lo = s'.comm.listenOnly) ∧
    e = .send (out.exceptionIn [.illegalFunction, .illegalDataAddress, .illegalDataValue])
              (out.exceptionIn [.serverDeviceFailure])
              (out.exceptionIn [.acknowledge, .serverDeviceBusy])
              false writeTimeout lo

/-- The log after a restart event ([APP] 6.8.1 sub-function 01, [APP] 6.10):
with data FF 00 the log is cleared, the restart byte stored or not; with
00 00 the log is left as it was or the restart byte is added ("Continue on
Error"); in "Stop on Error" mode "the byte is added to the log and the rest
of the log is cleared to zeros". -/
def RestartLog (clearLog : Bool) (log log' : List CommEvent) : Prop :=
  let zeros := pushEvent .restart (log.map fun _ => CommEvent.restart)
  if clearLog then log' = [] ∨ log' = [.restart] ∨ log' = zeros
  else log' = log ∨ log' = pushEvent .restart log ∨ log' = zeros

/-- The event log after a message ([APP] 6.10): the Receive Event, then the
Entered Listen Only Mode or restart event when the message caused one, then
the Send Event. For a restart the normal response "occurs before the restart
is executed", so the Send Event may come before the restart. -/
def LogStep (s : Server) (pdu : Bytes) (out : Outcome) (s' : Server) : Prop :=
  let log1 := pushEvent (receiveEvent s) s.comm.eventLog
  ∃ snd, SendEventOk s s' out snd ∧
    ((∃ cl, Restarted s pdu out s' cl ∧
        (RestartLog cl (pushEvent snd log1) s'.comm.eventLog ∨
         ∃ l2, RestartLog cl log1 l2 ∧ s'.comm.eventLog = pushEvent snd l2)) ∨
     ((¬ ∃ cl, Restarted s pdu out s' cl) ∧ Entered s s' ∧
        s'.comm.eventLog = pushEvent snd (pushEvent .enteredListenOnly log1)) ∨
     ((¬ ∃ cl, Restarted s pdu out s' cl) ∧ ¬ Entered s s' ∧
        s'.comm.eventLog = pushEvent snd log1))

/-- Invariants of the communication state: 16-bit counters and register,
"The event bytes field contains 0-64 bytes" ([APP] 6.8.1, 6.9, 6.10). -/
structure CommState.WellFormed (c : CommState) : Prop where
  eventCounter : c.eventCounter < 65536
  diagnosticRegister : c.diagnosticRegister < 65536
  counters : ∀ k, c.counters k < 65536
  eventLog : c.eventLog.length ≤ 64

/-- The data and communication invariants hold at every server boundary
([APP] 4.3, 6.8-6.21). Occupied transactions cannot exceed the advertised
capacity ([TCP] 4.4.2.1-4.4.2.2). -/
def Server.WellFormed (s : Server) : Prop :=
  s.caps.WellFormed ∧ s.data.WellFormed ∧ s.comm.WellFormed ∧
  s.openTransactions ≤ s.caps.maxServerTransactions ∧
  -- The optional diagnostic bit actually represents the flag ([APP] 6.8.1).
  match s.caps.overrunFlagBit with
  | none => True
  | some i => s.comm.diagnosticRegister / 2 ^ i.val % 2 =
      (if s.comm.overrunFlag then 1 else 0)

/-- At power-up the counters are cleared and the ASCII delimiter defaults
to LF ([APP] 6.8.1 sub-functions 03 and 0A, 6.9). A new server has no
instantiated TCP transactions ([TCP] 4.4.2.1-4.4.2.2). Other initial device
properties remain subject to their ordinary invariants. -/
def ServerInitial (s : Server) : Prop :=
  s.WellFormed ∧ s.openTransactions = 0 ∧ s.comm.eventCounter = 0 ∧
  (∀ counter, s.comm.counters counter = 0) ∧ s.comm.asciiDelimiter = 0x0A

/-- No transaction is available: the other requests the server is serving
hold all `NumberMaxOfSeverTransaction` of them ([TCP] 4.4.2.1, figure 16
"[No Transaction available]"). -/
abbrev NoTransactionFree (s : Server) : Prop :=
  s.caps.maxServerTransactions ≤ s.openTransactions

/-- The server, for one request from its indication to its response. After
the MBAP check (so only for a PDU of 1-253 bytes) the server instantiates a
transaction ([TCP] figure 16). When none is free it answers 06 SERVER DEVICE
BUSY and does nothing else ([TCP] 4.4.2.2: "In case of no more transactions
available, the server builds a MODBUS exception response (Exception code 6 :
Server Busy)"). Otherwise the request holds a transaction for the length of
the step and releases it, and a gateway may answer 0A or 0B ([APP] 7) in
place of the regular path. The other 06 case, a long-duration program
command in progress, is in `ExecStep`. Every message updates the counters
and the event log. The capabilities, the transactions held by other
requests and the wrong-state function codes do not change. -/
def ServerStep (s : Server) (pdu : Bytes) (s' : Server) (out : Outcome) : Prop :=
  s.WellFormed ∧ s'.WellFormed ∧
  s'.caps = s.caps ∧ s'.openTransactions = s.openTransactions ∧
  s'.wrongStateFor = s.wrongStateFor ∧
  CounterStep s pdu out s' ∧ LogStep s pdu out s' ∧
  if s.comm.listenOnly = true then ListenOnlyStep s pdu s' out
  else if pdu ≠ [] ∧ pdu.length ≤ maxPduLength ∧ NoTransactionFree s then
    out = .exception .serverDeviceBusy ∧ NoAction s s'
  else
    (pdu ≠ [] ∧ pdu.length ≤ maxPduLength ∧ s.caps.isGateway = true ∧
       (out = .exception .gatewayPathUnavailable ∨
        out = .exception .gatewayTargetDeviceFailedToRespond) ∧ NoAction s s') ∨
    RegularStep s pdu s' out

/-- Another request's indication passed the MBAP check and instantiated a
transaction while a free one was left ([TCP] figure 16 "[Transaction
available]"); it holds it until its response. Nothing else changes. -/
def TransactionInstantiated (s s' : Server) : Prop :=
  s.WellFormed ∧ s'.WellFormed ∧
  s.openTransactions < s.caps.maxServerTransactions ∧
  s' = { s with openTransactions := s.openTransactions + 1 }

/-- A request served at the same time sent its response and released its
transaction. Nothing else changes. -/
def TransactionReleased (s s' : Server) : Prop :=
  s.WellFormed ∧ s'.WellFormed ∧
  0 < s.openTransactions ∧ s' = { s with openTransactions := s.openTransactions - 1 }

/-- What the device's own logic may change between requests: the values of
its data (inputs follow the process, and its program may write any item and
the Run Indicator Status of [APP] 6.13), the busy status as program commands
complete ([APP] 6.9), the device-defined diagnostic register ([APP]
6.8.1 sub-function 02), and the function codes it is in the wrong state for
([APP] 7 exception 01, for example as it becomes configured). The items that exist, the identification objects,
the conformity level, the capabilities, the mode, the event counter, the
Diagnostics counters, the event log, the delimiter and the overrun flag
change only with requests or serial-port observations. -/
def LocalStep (s s' : Server) : Prop :=
  s.WellFormed ∧ s'.WellFormed ∧
  s'.caps = s.caps ∧
  (∀ a, (s'.data.coils a).isSome = (s.data.coils a).isSome) ∧
  (∀ a, (s'.data.discreteInputs a).isSome = (s.data.discreteInputs a).isSome) ∧
  (∀ a, (s'.data.inputRegisters a).isSome = (s.data.inputRegisters a).isSome) ∧
  (∀ a, (s'.data.holdingRegisters a).isSome = (s.data.holdingRegisters a).isSome) ∧
  (∀ f r, (s'.data.fileRecords f r).isSome = (s.data.fileRecords f r).isSome) ∧
  s'.data.deviceObjects = s.data.deviceObjects ∧ s'.data.conformity = s.data.conformity ∧
  s'.data.objectOrder = s.data.objectOrder ∧
  s'.comm.listenOnly = s.comm.listenOnly ∧ s'.comm.eventCounter = s.comm.eventCounter ∧
  s'.comm.counters = s.comm.counters ∧ s'.comm.eventLog = s.comm.eventLog ∧
  s'.comm.asciiDelimiter = s.comm.asciiDelimiter ∧ s'.comm.overrunFlag = s.comm.overrunFlag ∧
  s'.openTransactions = s.openTransactions

/-- Facts observed by a serial port, supplied by its framing layer.
`addressed` means unicast to this device; broadcast is separate. CRC
errors are distinguished because counter 0C specifically counts CRC
errors, while the event log records communication errors generally
([APP] 6.8.1, 6.10, 7). `processingFinished` records whether handling of
the received message completed, without executing its requested action;
the documents do not define whether fault handling counts as processing. -/
structure SerialObservation where
  addressed : Bool
  broadcast : Bool
  crcError : Bool
  otherCommunicationError : Bool
  characterOverrun : Bool
  processingFinished : Bool
  deriving DecidableEq, Repr

/-- The diagnostic counters count detected messages, CRC errors,
processed addressed or broadcast messages, unanswered addressed
messages, and addressed messages lost to overrun ([APP] 6.8.1).
No exception response is sent for a communication fault ([APP] 7). -/
def SerialObservation.counterDelta (o : SerialObservation) : DiagCounter → Nat
  | .busMessage => 1
  | .busCommunicationError => if o.crcError then 1 else 0
  | .serverMessage => if o.processingFinished && (o.addressed || o.broadcast) then 1 else 0
  | .serverNoResponse => if o.addressed then 1 else 0
  | .busCharacterOverrun => if o.addressed && o.characterOverrun then 1 else 0
  | _ => 0

/-- A serial-port fault, or a message addressed to another device, does
not execute a request or return a response ([APP] 7). It still updates
the counters and Receive Event ([APP] 6.8.1, 6.10). A Send Event with no
exception flags is stored if message handling finished; such events also
describe processing that returned no response. The overrun flag and its
mapped diagnostic bit are set on overrun, with other diagnostic bits
unchanged. Device-defined changes to those bits use `LocalStep`.

This transition consumes observed facts, not serial bytes. Correctly
received addressed requests use `ServerStep`; successful broadcast
processing and the framing algorithms belong to the separate serial-line
specification. A broadcast is not also an addressed unicast. -/
def SerialObservationStep (s : Server) (o : SerialObservation) (s' : Server)
    (out : Outcome) : Prop :=
  let communicationError := o.crcError || o.otherCommunicationError
  let received := CommEvent.receive communicationError o.characterOverrun
    s.comm.listenOnly o.broadcast
  let log := pushEvent received s.comm.eventLog
  let register :=
    if o.characterOverrun then
      match s.caps.overrunFlagBit with
      | none => s.comm.diagnosticRegister
      | some bit => s.comm.diagnosticRegister ||| 2 ^ bit.val
    else s.comm.diagnosticRegister
  s.WellFormed ∧ s'.WellFormed ∧ out = .silent ∧
  ¬ (o.addressed = true ∧ o.broadcast = true) ∧
  (communicationError = true ∨ o.characterOverrun = true ∨
    (o.addressed = false ∧ o.broadcast = false)) ∧
  (o.processingFinished = true → o.addressed = true ∨ o.broadcast = true) ∧
  s'.caps = s.caps ∧ s'.data = s.data ∧ s'.wrongStateFor = s.wrongStateFor ∧
  s'.openTransactions = s.openTransactions ∧
  s'.comm.listenOnly = s.comm.listenOnly ∧ s'.comm.busy = s.comm.busy ∧
  s'.comm.eventCounter = s.comm.eventCounter ∧
  s'.comm.asciiDelimiter = s.comm.asciiDelimiter ∧
  s'.comm.overrunFlag = (s.comm.overrunFlag || o.characterOverrun) ∧
  s'.comm.diagnosticRegister = register ∧
  (∀ counter, Bump16 (s.comm.counters counter) (o.counterDelta counter)
    (s'.comm.counters counter)) ∧
  s'.comm.eventLog =
    (if o.processingFinished then
       pushEvent (.send false false false false false s.comm.listenOnly) log
     else log)


/-- The response echoes the request's transaction and unit identifiers,
uses protocol zero, and carries the normal or exception PDU
([TCP] 4.4.2.5, [APP] 4.1). -/
def ResponseAdu (req : Adu) (out : Outcome) (rsp : Option Adu) : Prop :=
  req.WellFormed ∧
  match out with
  | .silent => rsp = none
  | .exception c =>
      ∃ fcb rest, req.pdu = fcb :: rest ∧
        rsp = some { transactionId := req.transactionId, protocolId := 0, unitId := req.unitId,
                     pdu := [exceptionFcByte fcb, c.toByte] }
  | .normal r =>
      ∃ q b, decodeRequest req.pdu = .ok q ∧ EncodesResponse q (.normal r) b ∧
        rsp = some { transactionId := req.transactionId, protocolId := 0, unitId := req.unitId,
                     pdu := b }

/-- The server over TCP. "The Protocol Identifier field has to be checked :
If it is different from MODBUS protocol type, the indication is simply
discarded" ([TCP] 4.4.2.2). A gateway discards the non-significant Unit
Identifier 0xFF instead of routing it to a serial device ([TCP] 4.4.1.2). -/
def ServerAduStep (s : Server) (req : Adu) (s' : Server) (rsp : Option Adu) : Prop :=
  s.WellFormed ∧ s'.WellFormed ∧
  if ¬ req.WellFormed ∨ req.protocolId ≠ 0 ∨
      (s.caps.isGateway = true ∧ req.unitId = 0xFF) then rsp = none ∧ s' = s
  else ∃ out, ServerStep s req.pdu s' out ∧ ResponseAdu req out rsp

/-- The server on what `decodeFrame` finds at the head of its receive
stream. [TCP] figure 16: "Parse the MBAP header -> [Error on MBAP] -> MB
Indication discarded": an MBAP Length outside 2-254 gets no response, no
transaction is instantiated, and the server is unchanged. A whole ADU goes
to `ServerAduStep`; an incomplete one waits for more bytes. -/
def ServerFrameStep (s : Server) (f : Frame) (s' : Server) (rsp : Option Adu) : Prop :=
  s.WellFormed ∧ s'.WellFormed ∧
  match f with
  | .error _ => rsp = none ∧ s' = s
  | .needMore => rsp = none ∧ s' = s
  | .adu a _ => ServerAduStep s a s' rsp


/-- A transaction the client has sent and not yet confirmed: "The
instantiation of a MODBUS transaction that enables the Client to memorize
all required information in order to bind later the response to the request
and to send the confirmation to the user application" ([TCP] 4.4.1.2). It
holds the Transaction Identifier, the request, its target and the number of
retries sent so far (figure 11). -/
structure Txn where
  tid : Nat
  req : Request
  target : UnitTarget
  retries : Nat
  /-- User operation owning a segmented identification stream. Independent
  operations may read the same device concurrently ([TCP] 4.4.1.2). -/
  operation : Nat := 0
  deriving DecidableEq, Repr

/-- The client's outstanding requests on one connection: "at a time, on a TCP
connection, this identifier must be unique"; the number outstanding is at
most "NumberMaxOfClientTransaction", which "can take a value from 1 to 16"
([TCP] 4.4.1.2, 4.2.1 rule 4). -/
def ClientPendingOk (pending : List Txn) (maxTransactions : Nat) : Prop :=
  (pending.map Txn.tid).Nodup ∧ 1 ≤ maxTransactions ∧ maxTransactions ≤ 16 ∧
  pending.length ≤ maxTransactions ∧
  ∀ t ∈ pending, t.tid < 65536 ∧ EncodesRequest t.req (encodeRequest t.req)

/-- What a client sends for `req` to `target`, with `pending` the
transactions outstanding on the connection: the bytes `encodeAdu a`, whose
Length is "a byte count of the following fields, including the Unit
Identifier and data fields", with Protocol Identifier "0 = MODBUS protocol"
(both "Initialized by the client", [TCP] 3.1.3), a PDU that encodes `req`, a
16-bit Transaction Identifier that is unique among the pending ones ("at a
time, on a TCP connection, this identifier must be unique"), and the Unit
Identifier for the target ([TCP] 4.4.1.2). The new transaction is then
pending, within NumberMaxOfClientTransaction ([TCP] 4.2.1). -/
def ClientSend (pending : List Txn) (maxTransactions : Nat) (target : UnitTarget)
    (req : Request) (a : Adu) (previous : Option DevIdResponse := none)
    (operation : Nat := 0) : Prop :=
  a.protocolId = 0 ∧ a.transactionId < 65536 ∧
  a.transactionId ∉ pending.map Txn.tid ∧
  EncodesRequest req a.pdu ∧ UnitIdOk target a.unitId ∧
  ClientPendingOk (⟨a.transactionId, req, target, 0, operation⟩ :: pending) maxTransactions ∧
  match req with
  | .readDeviceIdentification code obj =>
      DevIdContinuation previous code obj ∧
      (code ≠ .specific → ∀ t ∈ pending, t.operation = operation → t.target = target →
        ∀ other, t.req ≠ .readDeviceIdentification code other)
  | _ => True

inductive ClientReceive where
  /-- "If the Transaction Identifier doesn't refer to any MODBUS pending
  transaction, the response must be discarded." -/
  | discard
  /-- A response to the pending transaction `t`: "the response must be
  parsed in order to send a MODBUS Confirmation to the User Application
  (positive or negative confirmation)". -/
  | confirmation (t : Txn) (c : Confirmation)
  deriving DecidableEq, Repr

/-- The client on receiving a response ADU ([TCP] 4.4.1.3). "After the
verification of the Protocol Identifier that must be 0x0000": any other
value is a response of incorrect format, a negative confirmation. The Unit
Identifier from a directly connected server "is not significant ... and must
be discarded", so it plays no part. -/
def clientReceive (pending : List Txn) (a : Adu) : ClientReceive :=
  match pending.find? (fun t => t.tid = a.transactionId) with
  | none => .discard
  | some t =>
      if a.protocolId ≠ 0 then .confirmation t (.negative .badProtocolId)
      else if ¬ a.WellFormed then .confirmation t (.negative .lengthMismatch)
      else match t.target with
        | .direct => .confirmation t (confirm t.req a.pdu)
        | .gateway slave =>
            if a.unitId.val ≠ slave then .confirmation t (.negative .badUnitId)
            else .confirmation t (confirm t.req a.pdu)

/-- Progress of one user operation's identification stream. The response
supplies the next request's identifier; accumulated identifiers prevent
repeating objects or finishing before mandatory objects have arrived
([APP] 6.21). -/
structure DeviceIdStream where
  operation : Nat
  target : UnitTarget
  previous : DevIdResponse
  receivedIds : List Nat
  deriving DecidableEq, Repr

/-- The client on one connection ([TCP] 4.4.1, figure 11). The parameters
NumberMaxOfClientTransaction ([TCP] 4.2.1) and the "Retries number" of
figure 11 are the client's own; `connected` is whether its TCP connection
to the server is open. -/
structure Client where
  maxTransactions : Nat
  maxRetries : Nat
  pending : List Txn
  connected : Bool
  /-- Separate user operations retain separate progress, including when
  they query the same device with the same access code. -/
  deviceIdStreams : List DeviceIdStream := []
  deriving DecidableEq, Repr

/-- The retained continuation belongs to this target and access code;
unrelated responses cannot authorize a continuation ([APP] 6.21). -/
def Client.deviceIdStream (c : Client) (operation : Nat) (target : UnitTarget)
    (req : Request) : Option DeviceIdStream :=
  match req with
  | .readDeviceIdentification code _ =>
      c.deviceIdStreams.find? fun p =>
        p.operation = operation && p.target = target && p.previous.code = code
  | _ => none

/-- The preceding response of this logical stream supplies its next
object identifier ([APP] 6.21). -/
def Client.previousDeviceId (c : Client) (operation : Nat) (target : UnitTarget)
    (req : Request) : Option DevIdResponse :=
  (c.deviceIdStream operation target req).map DeviceIdStream.previous

/-- An unknown requested object causes the server to restart at zero
([APP] 6.21); such a response starts a new accumulation. Otherwise the
objects continue the same operation's previous pages. -/
def Client.deviceIdReceived (c : Client) (t : Txn) (r : DevIdResponse) : List Nat :=
  let previous :=
    if r.objects.head?.map Prod.fst = some 0 then []
    else ((c.deviceIdStream t.operation t.target t.req).map DeviceIdStream.receivedIds).getD []
  previous ++ r.objects.map Prod.fst

/-- Parse a response in its stream context as well as its transaction
context. A complete stream includes every mandatory basic object; its
continuation names an object not already returned ([APP] 6.21). -/
def Client.receive (c : Client) (a : Adu) : ClientReceive :=
  match clientReceive c.pending a with
  | .confirmation t (.positive (.normal (.readDeviceIdentification r))) =>
      let ids := c.deviceIdReceived t r
      if r.code ≠ .specific ∧
          ¬ (ids.Nodup ∧
             (if r.moreFollows then r.nextObjectId ∉ ids
              else [0, 1, 2].all (fun i => i ∈ ids))) then
        .confirmation t (.negative .badDeviceIdStream)
      else .confirmation t (.positive (.normal (.readDeviceIdentification r)))
  | result => result

/-- Only a successful stream response changes the continuation. Completion
removes it, so the next stream begins at object zero ([APP] 6.21). -/
def Client.rememberDeviceId (c : Client) (t : Txn) (r : Response) :
    List DeviceIdStream :=
  match r with
  | .normal (.readDeviceIdentification dr) =>
      if dr.code = .specific then c.deviceIdStreams
      else
        let rest := c.deviceIdStreams.filter fun p =>
          !(p.operation = t.operation && p.target = t.target && p.previous.code = dr.code)
        if dr.moreFollows then
          ⟨t.operation, t.target, dr, c.deviceIdReceived t dr⟩ :: rest
        else rest
  | _ => c.deviceIdStreams

/-- Client state respects its transaction bounds and retains only one
incomplete stream per target and access code ([TCP] 4.4.1.2, [APP] 6.21). -/
def Client.WellFormed (c : Client) : Prop :=
  ClientPendingOk c.pending c.maxTransactions ∧
  (c.deviceIdStreams.map fun p => (p.operation, p.target, p.previous.code)).Nodup ∧
  ∀ p ∈ c.deviceIdStreams, p.previous.code ≠ .specific ∧ p.previous.moreFollows = true ∧
    p.receivedIds.Nodup ∧ 0 ∈ p.receivedIds ∧ p.previous.nextObjectId ∉ p.receivedIds

/-- A new client has no transactions or fabricated stream history. Later
history is populated only by validated responses in `ClientStep`
([TCP] 4.4.1.2, [APP] 6.21). -/
def ClientInitial (c : Client) : Prop :=
  c.WellFormed ∧ c.pending = [] ∧ c.deviceIdStreams = [] ∧ c.connected = false

/-- "A MODBUS client can receive three events" ([TCP] 4.4.1.1), the error
the TCP management gives back on a send, and the server's close request
([TCP] 4.2.1 rule 2). -/
inductive ClientEvent where
  /-- "A new demand from the user application to send a request". -/
  | demand (target : UnitTarget) (req : Request) (operation : Nat := 0)
  /-- "A response from the TCP management": a response ADU. -/
  | response (a : Adu)
  /-- "The expiration of a Time out due to a non-response" for the
  transaction `tid` (figure 11 "Waiting_response_timer_expires"). -/
  | timerExpired (tid : Nat)
  /-- "The lower layer ( TCP management module) can give back an error due
  to a TCP connection error, or some other errors" (figure 11 "[Send Not
  OK]") for the transaction `tid`. -/
  | sendFailed (tid : Nat)
  /-- The server closes the connection ([TCP] 4.2.1 rule 2). -/
  | closeRequest
  deriving DecidableEq, Repr

/-- Why a transaction is confirmed negatively. -/
inductive NegativeReason where
  /-- Figure 12: "[No Transaction available]" leads to "Send a negative
  confirmation to the user application". -/
  | noTransactionAvailable
  /-- Figure 11: "[Send Not OK]". -/
  | sendError
  /-- Figure 11: the response timer expired and "[Retries number reached]". -/
  | timeout
  /-- [TCP] 4.4.1.3: "non expected function code" or "the format of the
  response is incorrect". -/
  | badResponse (e : ResponseError)
  deriving DecidableEq, Repr

inductive ClientAction where
  /-- Send the request ADU `encodeAdu a` to the TCP management. -/
  | send (a : Adu)
  /-- A positive confirmation of transaction `tid` to the user application:
  a normal or an exception response ([TCP] 4.4.1.3). -/
  | positive (tid : Nat) (r : Response)
  /-- A negative confirmation of `req` to the user application, with the
  transaction it had, if one was instantiated. -/
  | negative (req : Request) (tid : Option Nat) (why : NegativeReason)
  /-- Close the TCP connection. -/
  | closeConnection
  deriving DecidableEq, Repr

/-- The transactions other than `t`. -/
def Client.without (c : Client) (t : Txn) : List Txn := c.pending.filter (fun u => u.tid ≠ t.tid)

/-- The transaction ends with a negative confirmation and is no longer
pending, so a later response with its Transaction Identifier is discarded
([TCP] 4.4.1.3). -/
def GiveUp (c : Client) (t : Txn) (why : NegativeReason) (c' : Client)
    (acts : List ClientAction) : Prop :=
  c'.pending = c.without t ∧ c'.connected = c.connected ∧
  acts = [.negative t.req (some t.tid) why]

/-- Figure 11: "[Retries number not reached]" leads to "Send MODBUS request"
again. The retry is an ADU a client may send for the same request and
target; whether it keeps the Transaction Identifier is not said, so any one
unique among the other pending transactions is allowed. The connection is
reopened if it was closed ("The connection can be reopened when required",
[TCP] 4.2.1 rule 2). -/
def Retry (c : Client) (t : Txn) (c' : Client) (acts : List ClientAction) : Prop :=
  t.retries < c.maxRetries ∧
  ∃ a, ClientSend (c.without t) c.maxTransactions t.target t.req a
      (c.previousDeviceId t.operation t.target t.req) t.operation ∧
    c'.pending = ⟨a.transactionId, t.req, t.target, t.retries + 1, t.operation⟩ :: c.without t ∧
    c'.connected = true ∧ acts = [.send a]

/-- The client's steps ([TCP] 4.4.1, figures 11 and 12, 4.2.1 rule 2). Its
parameters never change.
* A demand: if a transaction is available (fewer than
  NumberMaxOfClientTransaction pending), the request is sent and becomes
  pending, reopening the connection if needed; otherwise the user
  application gets a negative confirmation and nothing is sent.
* A response: discarded when its Transaction Identifier is not pending;
  otherwise a positive or a negative confirmation ends the transaction
  ([TCP] 4.4.1.3 and figure 13: an incorrect response is "signaled to the
  user application using a Negative Confirmation").
* Timer expiry: "A new retry can be sent on the network or a negative
  confirmation can be sent to the User Application" ([TCP] 4.4.1.1): a retry
  below the retry limit, a negative confirmation at it.
* A send error: a negative confirmation.
* A close request from the server: "the MODBUS client must be capable of
  accepting a close request from the server and closing the connection"
  ([TCP] 4.2.1 rule 2). The pending transactions stay; their timers decide
  them. -/
def ClientStep (c : Client) (ev : ClientEvent) (c' : Client) (acts : List ClientAction) : Prop :=
  c.WellFormed ∧ c'.WellFormed ∧
  c'.maxTransactions = c.maxTransactions ∧ c'.maxRetries = c.maxRetries ∧
  c'.deviceIdStreams = (match ev with
    | .response a => match c.receive a with
      | .confirmation t (.positive r) => c.rememberDeviceId t r
      | _ => c.deviceIdStreams
    | _ => c.deviceIdStreams) ∧
  let same := c'.pending = c.pending ∧ c'.connected = c.connected
  match ev with
  | .demand target req operation =>
      (c.pending.length < c.maxTransactions ∧
         ∃ a, ClientSend c.pending c.maxTransactions target req a
             (c.previousDeviceId operation target req) operation ∧
           c'.pending = ⟨a.transactionId, req, target, 0, operation⟩ :: c.pending ∧
           c'.connected = true ∧ acts = [.send a]) ∨
      (c.maxTransactions ≤ c.pending.length ∧ same ∧
         acts = [.negative req none .noTransactionAvailable])
  | .response a =>
      match c.receive a with
      | .discard => same ∧ acts = []
      | .confirmation t (.positive r) =>
          c'.pending = c.without t ∧ c'.connected = c.connected ∧ acts = [.positive t.tid r]
      | .confirmation t (.negative e) => GiveUp c t (.badResponse e) c' acts
  | .timerExpired tid =>
      match c.pending.find? (fun t => t.tid = tid) with
      | none => same ∧ acts = []
      | some t => Retry c t c' acts ∨ (c.maxRetries ≤ t.retries ∧ GiveUp c t .timeout c' acts)
  | .sendFailed tid =>
      match c.pending.find? (fun t => t.tid = tid) with
      | none => same ∧ acts = []
      | some t => GiveUp c t .sendError c' acts
  | .closeRequest => c'.pending = c.pending ∧ c'.connected = false ∧ acts = [.closeConnection]

/-- The role an entity has on one TCP connection. -/
inductive FlowRole where
  | client
  | server
  deriving DecidableEq, Repr

inductive AduKind where
  | request
  | response
  deriving DecidableEq, Repr

/-- [TCP] 4.2.1 rule 5: "In case of a bi-directional communication between
two remote MODBUS entities ( each of them is client and server), it is
necessary to open separate connections for the client data flow and for the
server data flow." Each connection of an entity has one role. On a
connection where it is the client it sends only requests and handles what it
receives as responses (`ClientStep`); where it is the server it sends only
responses and handles what it receives as indications (`ServerFrameStep`). -/
def FlowAllows : FlowRole → (sent : Bool) → AduKind → Prop
  | .client, true, k => k = .request
  | .client, false, k => k = .response
  | .server, true, k => k = .response
  | .server, false, k => k = .request

/-- An entity's connections, each with its one role, and the ADUs it sends
(`true`) and receives (`false`) on them. -/
def SeparateFlows {Conn : Type} (roles : List (Conn × FlowRole))
    (traffic : List (Conn × Bool × AduKind)) : Prop :=
  (roles.map Prod.fst).Nodup ∧
  ∀ conn sent k, (conn, sent, k) ∈ traffic →
    ∃ r, (conn, r) ∈ roles ∧ FlowAllows r sent k

/-- Offsets at which the pieces of a list of byte strings start and end. -/
def boundaries (xs : List Bytes) : List Nat := xs.scanl (fun acc x => acc + x.length) 0

/-- "A TCP frame must transport only one MODBUS ADU" ([TCP] 4.2.1 rule 6): the
segments a sender emits carry a sequence of whole ADUs, and every ADU
boundary is a segment boundary. -/
def OneAduPerSegment (segments : List Bytes) : Prop :=
  ∃ adus : List Adu, (∀ a ∈ adus, a.WellFormed) ∧
    segments.flatten = (adus.map encodeAdu).flatten ∧
    ∀ b ∈ boundaries (adus.map encodeAdu), b ∈ boundaries segments

/-! ## TCP connection and configuration obligations ([TCP] 4.1-4.3) -/

/-- Port 502 remains available even when an application selects another
port; it is the default listening port ([TCP] 4.1, 4.2.1.2). -/
def ListeningPortsOk (selectedPort : Nat) (ports : List Nat) : Prop :=
  selectedPort ∈ ports ∧ 502 ∈ ports ∧ ∀ p ∈ ports, 1 ≤ p ∧ p < 65536

/-- The default Modbus server port ([TCP] 3.1.3, 4.1). -/
def defaultServerPort : Nat := 502

/-- A connection's endpoints, role and pool-management facts. `openedAt`
orders connections by establishment time; `unused` means no communication
currently needs the connection ([TCP] 4.2.1). -/
structure TcpConnection where
  id : Nat
  peer : UInt32
  localPort : Nat
  remotePort : Nat
  role : FlowRole
  openedAt : Nat
  unused : Bool
  deriving DecidableEq, Repr

/-- Client source ports are above 1024 and distinct for each client
connection; server connections use a listening port ([TCP] 4.2.1.2).
Application-specific remote ports are allowed by [TCP] 4.1. -/
def TcpConnectionsOk (ports : List Nat) (connections : List TcpConnection) : Prop :=
  ListeningPortsOk defaultServerPort ports ∧
  (connections.map TcpConnection.id).Nodup ∧
  ((connections.filter fun c => c.role = .client).map TcpConnection.localPort).Nodup ∧
  ∀ c ∈ connections, c.localPort < 65536 ∧ 1 ≤ c.remotePort ∧ c.remotePort < 65536 ∧
    match c.role with
    | .client => 1024 < c.localPort
    | .server => c.localPort ∈ ports

/-- In security mode an unconfigured peer is forbidden, as is an explicit
denial; disabling this optional mode permits connections ([TCP] 4.2.3).
The policy is fixed configuration, not a choice made for each request. -/
def ConnectionAuthorized (securityMode : Bool) (policy : UInt32 → Option Bool)
    (peer : UInt32) : Prop :=
  securityMode = false ∨ policy peer = some true

/-- Access control is a decision from the configured mode and peer entry
([TCP] 4.2.3). -/
instance (mode : Bool) (policy : UInt32 → Option Bool) (peer : UInt32) :
    Decidable (ConnectionAuthorized mode policy peer) := by
  unfold ConnectionAuthorized
  infer_instance

/-- The two automatic-management pools and the configured per-peer limit
for marked devices ([TCP] 4.2.1.1). Priority connections are never closed
on local initiative; remote close requests remain valid. -/
structure ConnectionPolicy where
  securityMode : Bool
  permission : UInt32 → Option Bool
  marked : UInt32 → Bool
  priorityCapacity : Nat
  ordinaryCapacity : Nat
  priorityPeerLimit : UInt32 → Nat
  /-- Each reserved slot is assigned a peer address ([TCP] 4.2.1.1). -/
  prioritySlots : List UInt32
  clientCapacity : Nat

/-- Reserved quotas fit in the priority pool, so another marked peer
cannot exhaust a peer's reservation ([TCP] 4.2.1.1). -/
def ConnectionPolicy.WellFormed (p : ConnectionPolicy) : Prop :=
  p.prioritySlots.length ≤ p.priorityCapacity ∧
  ∀ peer, (p.marked peer = true ↔ peer ∈ p.prioritySlots) ∧
    p.priorityPeerLimit peer = p.prioritySlots.count peer

/-- Count only server connections belonging to the selected pool
([TCP] 4.2.1.1). Client connections have separate resource limits. -/
def poolConnections (p : ConnectionPolicy) (priority : Bool)
    (cs : List TcpConnection) : List TcpConnection :=
  cs.filter fun c => c.role = .server && p.marked c.peer = priority

/-- Both pool limits and every configured marked-peer limit hold
([TCP] 4.2.1.1). -/
def PoolsOk (p : ConnectionPolicy) (cs : List TcpConnection) : Prop :=
  p.WellFormed ∧
  (cs.filter fun c => c.role = .client).length ≤ p.clientCapacity ∧
  (poolConnections p true cs).length ≤ p.priorityCapacity ∧
  (poolConnections p false cs).length ≤ p.ordinaryCapacity ∧
  ∀ peer, p.marked peer = true →
    ((poolConnections p true cs).filter fun c => c.peer = peer).length ≤ p.priorityPeerLimit peer

/-- Only an unmarked connection can be closed locally. Remote termination
must be accepted for either pool ([TCP] 4.2.1.1 and rule 2). -/
def ConnectionClose (p : ConnectionPolicy) (remoteInitiated : Bool)
    (cs : List TcpConnection) (victim : TcpConnection) (cs' : List TcpConnection) : Prop :=
  PoolsOk p cs ∧ PoolsOk p cs' ∧ (cs.map TcpConnection.id).Nodup ∧
  victim ∈ cs ∧ (remoteInitiated = true ∨ victim.role = .client ∨
    p.marked victim.peer = false) ∧
  cs' = cs.filter (fun c => c.id ≠ victim.id)

/-- New server connections obey access control and pool limits. An
authorized marked peer is admitted when its configured quota has room.
An unmarked peer displaces the oldest ordinary connection when that pool
is full ([TCP] 4.2.1.1). Zero capacity or a full marked quota refuses the
new connection; no priority connection is evicted. -/
def AcceptConnection (p : ConnectionPolicy) (ports : List Nat)
    (cs : List TcpConnection) (incoming : TcpConnection)
    (cs' : List TcpConnection) (accepted : Bool) : Prop :=
  TcpConnectionsOk ports cs ∧ PoolsOk p cs ∧
  TcpConnectionsOk ports cs' ∧ PoolsOk p cs' ∧
  incoming.role = .server ∧ incoming.localPort ∈ ports ∧
  1 ≤ incoming.remotePort ∧ incoming.remotePort < 65536 ∧
  incoming.id ∉ cs.map TcpConnection.id ∧
  (∀ c ∈ cs, c.openedAt ≤ incoming.openedAt) ∧
  if ¬ ConnectionAuthorized p.securityMode p.permission incoming.peer then
    accepted = false ∧ cs' = cs
  else if p.marked incoming.peer then
    if (poolConnections p true cs).length < p.priorityCapacity ∧
       ((poolConnections p true cs).filter fun c => c.peer = incoming.peer).length <
         p.priorityPeerLimit incoming.peer then
      accepted = true ∧ cs' = cs ++ [incoming]
    else accepted = false ∧ cs' = cs
  else if (poolConnections p false cs).length < p.ordinaryCapacity then
    accepted = true ∧ cs' = cs ++ [incoming]
  else if p.ordinaryCapacity = 0 then accepted = false ∧ cs' = cs
  else accepted = true ∧ ∃ oldest ∈ poolConnections p false cs,
    (∀ c ∈ poolConnections p false cs, oldest.openedAt ≤ c.openedAt) ∧
    cs' = (cs.filter fun c => c.id ≠ oldest.id) ++ [incoming]

/-- Automatic client connection establishment enforces its resource limit.
At capacity it may refuse or reclaim an unused client connection; closing
the oldest unused connection is recommended, not the only policy
([TCP] 4.2.1.1). `established` is the transport's success or failure
result (figure 7). Active communication is preserved under 4.2.1.2. -/
def OpenClientConnection (p : ConnectionPolicy) (ports : List Nat)
    (cs : List TcpConnection) (incoming : TcpConnection)
    (cs' : List TcpConnection) (opened : Bool) (established : Bool := true) : Prop :=
  TcpConnectionsOk ports cs ∧ PoolsOk p cs ∧
  TcpConnectionsOk ports cs' ∧ PoolsOk p cs' ∧
  incoming.role = .client ∧ 1024 < incoming.localPort ∧ incoming.localPort < 65536 ∧
  1 ≤ incoming.remotePort ∧ incoming.remotePort < 65536 ∧
  incoming.id ∉ cs.map TcpConnection.id ∧
  (∀ c ∈ cs, c.openedAt ≤ incoming.openedAt) ∧
  let clients := cs.filter fun c => c.role = .client
  let idle := clients.filter TcpConnection.unused
  if established = false then opened = false ∧ cs' = cs
  else if clients.length < p.clientCapacity then opened = true ∧ cs' = cs ++ [incoming]
  else (opened = false ∧ cs' = cs) ∨
    (opened = true ∧ ∃ unused ∈ idle,
      cs' = (cs.filter fun c => c.id ≠ unused.id) ++ [incoming])

/-- The recommended oldest-unused client reclamation policy
([TCP] 4.2.1.1, figure 7); it is not a mandatory part of admission. -/
def OldestUnusedClient (cs : List TcpConnection) (victim : TcpConnection) : Prop :=
  victim ∈ cs ∧ victim.role = .client ∧ victim.unused = true ∧
  ∀ c ∈ cs, c.role = .client → c.unused = true → victim.openedAt ≤ c.openedAt

/-- [TCP] 4.2.2.3: after a reboot of the client, "it is advised to ensure
that different source port numbers than the previous one are used for a
connection opening" (advice, so not part of `TcpConnectionsOk`).
`beforeReboot` holds the client source ports in use before the reboot. -/
def RebootSourcePortsFresh (beforeReboot : List Nat) (connections : List TcpConnection) : Prop :=
  ∀ c ∈ connections, c.role = .client → c.localPort ∉ beforeReboot

/-- [TCP] 4.2.1.1 rule 1: "Without explicit user requirement, it is
recommended to implement the automatic TCP connection management" (a
recommendation). -/
def AutomaticManagementByDefault (explicitRequired automatic : Bool) : Prop :=
  explicitRequired = false → automatic = true

/-- [TCP] 4.2.1.1 rule 3: "It is recommended for a MODBUS Client to open a
minimum of TCP connections with a remote MODBUS server (with the same IP
address). One connection per application could be a good choice" (a
recommendation). `applications peer` is the number of local applications
that communicate with `peer`. -/
def ClientConnectionsMinimal (applications : UInt32 → Nat)
    (connections : List TcpConnection) : Prop :=
  ∀ peer, (connections.filter fun c => c.role = .client && c.peer = peer).length ≤
    applications peer

/-- [APP] 7, code 06: "The client should retransmit the message later when
the server is free" (a SHOULD). The exception reaches the user application
as a positive confirmation ([TCP] 4.4.1.3), so the retransmission is a new
demand of the same request to the same target among the client's later
events; it is not a step of `ClientStep`. -/
def RetransmitsAfterBusy (target : UnitTarget) (req : Request)
    (later : List ClientEvent) : Prop :=
  ∃ operation, ClientEvent.demand target req operation ∈ later

/-- When communications finish, the client initiates closing; while they
continue, its connection remains open unless the remote closes it
or the transport reports an error ([TCP] 4.2.1.2: "The connection has to
maintain open during all the MODBUS communications"; rule 2, which
recommends not opening and closing it for each transaction; 4.2.2). -/
def ClientConnectionLifetime (communicationsFinished remoteClosed locallyClosed : Bool)
    (transportError : Bool := false) : Prop :=
  (communicationsFinished = true → locallyClosed = true) ∧
  (remoteClosed = true → locallyClosed = true) ∧
  (communicationsFinished = false → remoteClosed = false → transportError = false →
    locallyClosed = false)

/-- IPv4 endpoint configuration required by [TCP] 4.3.3.1. The subnet mask
retains the address class's network bits. A configured gateway is on the
same subnet; no-gateway configurations use loopback or the local address,
never zero. The remaining subnet bits are not prescribed by this source. -/
def IpConfigurationOk (localAddress mask : UInt32)
    (gateway : UInt32) : Prop :=
  let first := localAddress.toNat / 2 ^ 24
  let classMask : UInt32 :=
    if first < 128 then 0xFF000000 else if first < 192 then 0xFFFF0000 else 0xFFFFFF00
  first < 224 ∧ (mask &&& classMask) = classMask ∧ gateway ≠ 0 ∧
  (gateway = 0x7F000001 ∨ (gateway &&& mask) = (localAddress &&& mask))

/-- Socket high-water marks stay below internal driver resources so the
TCP window closes before those resources are exhausted ([TCP] 4.3.2).
The standard gives no fixed sizes. -/
def SocketBuffersOk (receiveBuffer sendBuffer driverResources : Nat) : Prop :=
  0 < receiveBuffer ∧ 0 < sendBuffer ∧
  receiveBuffer < driverResources ∧ sendBuffer < driverResources


set_option maxRecDepth 100000

-- [TCP] 4.4.1.3: gateway replies identify the requested serial device.
example : clientReceive [⟨1, .readCoils 0 1, .gateway 7, 0, 0⟩]
    { transactionId := 1, protocolId := 0, unitId := 8, pdu := [1, 1, 1] } =
    .confirmation ⟨1, .readCoils 0 1, .gateway 7, 0, 0⟩ (.negative .badUnitId) := by rfl
-- A directly connected server's Unit Identifier is discarded.
example : clientReceive [⟨1, .readCoils 0 1, .direct, 0, 0⟩]
    { transactionId := 1, protocolId := 0, unitId := 8, pdu := [1, 1, 1] } =
    .confirmation ⟨1, .readCoils 0 1, .direct, 0, 0⟩
      (.positive (.normal (.readCoils [true]))) := by rfl

-- [TCP] 4.2.3: an unconfigured peer is denied in security mode.
example : ¬ ConnectionAuthorized true (fun _ => none) 1 := by
  simp [ConnectionAuthorized]
-- [TCP] 4.1: an additional service port does not replace port 502.
example : ¬ ListeningPortsOk 1502 [1502] := by
  simp [ListeningPortsOk]

-- [APP] 6.21: repeating an object from an earlier page is not a continuation.
example :
    let client : Client :=
      { maxTransactions := 2, maxRetries := 1, connected := true,
        pending := [⟨2, .readDeviceIdentification .basic 1, .direct, 0, 0⟩],
        deviceIdStreams :=
          [⟨0, .direct,
            { code := .basic, conformity := 1, moreFollows := true,
              nextObjectId := 1, objects := [(0, []), (2, [])] }, [0, 2]⟩] }
    client.receive
      { transactionId := 2, protocolId := 0, unitId := 0xFF,
        pdu := [0x2B, 0x0E, 1, 1, 0, 0, 2, 1, 0, 2, 0] } =
      .confirmation ⟨2, .readDeviceIdentification .basic 1, .direct, 0, 0⟩
        (.negative .badDeviceIdStream) := by rfl

-- [APP] 6.21: the last page completes the same stream in its device order.
example :
    let client : Client :=
      { maxTransactions := 2, maxRetries := 1, connected := true,
        pending := [⟨2, .readDeviceIdentification .basic 1, .direct, 0, 0⟩],
        deviceIdStreams :=
          [⟨0, .direct,
            { code := .basic, conformity := 1, moreFollows := true,
              nextObjectId := 1, objects := [(0, []), (2, [])] }, [0, 2]⟩] }
    client.receive
      { transactionId := 2, protocolId := 0, unitId := 0xFF,
        pdu := [0x2B, 0x0E, 1, 1, 0, 0, 1, 1, 0] } =
      .confirmation ⟨2, .readDeviceIdentification .basic 1, .direct, 0, 0⟩
        (.positive (.normal (.readDeviceIdentification
          { code := .basic, conformity := 1, moreFollows := false,
            nextObjectId := 0, objects := [(1, [])] }))) := by rfl


example : DevIdContinuation
    (some ⟨.basic, 1, true, 2,
      [(0, "Company identification".toUTF8.data.toList.map (Wire.byte ∘ UInt8.toNat)),
       (1, "Product code XXXXXXXXXXXXXXXX".toUTF8.data.toList.map (Wire.byte ∘ UInt8.toNat))]⟩)
    .basic 2 := by right; exact ⟨rfl, rfl, rfl⟩

example : clientReceive []
    ⟨0x1501, 0, 0xFF, [3, 2, 0, 1]⟩ = .discard := by rfl
example : clientReceive [⟨0x1501, .readHoldingRegisters 4 1, .direct, 0, 0⟩]
    ⟨0x1501, 1, 0xFF, [3, 2, 0, 1]⟩ =
    .confirmation ⟨0x1501, .readHoldingRegisters 4 1, .direct, 0, 0⟩
      (.negative .badProtocolId) := by rfl

-- TCP figures 11-12: a named protocol-level demand/confirmation trace.
private def exampleClientIdle : Client :=
  { maxTransactions := 1, maxRetries := 0, connected := true, pending := [], deviceIdStreams := [] }
private def exampleClientWaiting : Client :=
  { exampleClientIdle with pending := [⟨0x1501, .readHoldingRegisters 4 1, .direct, 0, 0⟩] }
private def exampleRequestAdu : Adu := ⟨0x1501, 0, 0xFF, [3, 0, 4, 0, 1]⟩
private def exampleResponseAdu : Adu := ⟨0x1501, 0, 0xFF, [3, 2, 0, 42]⟩

private theorem exampleClientsValid :
    exampleClientIdle.WellFormed ∧ exampleClientWaiting.WellFormed := by
  have encoded : EncodesRequest (.readHoldingRegisters 4 1)
      (encodeRequest (.readHoldingRegisters 4 1)) := rfl
  simp [Client.WellFormed, ClientPendingOk, exampleClientIdle, exampleClientWaiting, encoded]

example :
    ClientStep exampleClientIdle (.demand .direct (.readHoldingRegisters 4 1))
      exampleClientWaiting [.send exampleRequestAdu] ∧
    ClientStep exampleClientWaiting (.response exampleResponseAdu)
      exampleClientIdle [.positive 0x1501 (.normal (.readHoldingRegisters [42]))] := by
  constructor
  · refine ⟨exampleClientsValid.1, exampleClientsValid.2, rfl, rfl, rfl,
      Or.inl ⟨by decide, exampleRequestAdu, ?_, rfl, rfl, rfl⟩⟩
    refine ⟨rfl, by decide, by decide, rfl, Or.inl rfl, ?_, trivial⟩
    have encoded : EncodesRequest (.readHoldingRegisters 4 1)
        (encodeRequest (.readHoldingRegisters 4 1)) := rfl
    simp [ClientPendingOk, exampleRequestAdu, exampleClientIdle, encoded]
  · exact ⟨exampleClientsValid.2, exampleClientsValid.1, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- A named bad trace confirms a different value than the received register.
private def exampleBadClientActions : List ClientAction :=
  [.positive 0x1501 (.normal (.readHoldingRegisters [43]))]

example : ¬ ClientStep exampleClientWaiting (.response exampleResponseAdu)
    exampleClientIdle exampleBadClientActions := by
  intro h
  have wrong := h.2.2.2.2.2.2.2
  exact (by decide : exampleBadClientActions ≠
    [.positive 0x1501 (.normal (.readHoldingRegisters [42]))]) wrong


end Modbus
