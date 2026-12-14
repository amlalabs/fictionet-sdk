import Modbus.Spec.Application.Part1

section

namespace Modbus

/- Modbus text (verbatim):
[APP] 6.21:
      If the Object Id does not match any known object, the server responds as if object 0 were
      pointed out (restart at the beginning).
      In case of an individual access: ReadDevId code 04, the Object Id in the request gives
      the identification of the object to obtain, and if the Object Id doesn't match to any known
      object, the server returns an exception response with exception code = 02 (Illegal data
      address).
      If the server device is asked for a description level ( readDevice Code )higher that its
      conformity level , It must respond in accordance with its actual conformity level.
[APP] 6.21:
      Request parameters description :
      A MODBUS Encapsulated Interface assigned number 14 identifies the Read identification
      request.
      The parameter " Read Device ID code " allows to define four access types :
              01: request to get the basic device identification (stream access)
              02: request to get the regular device identification (str eam access)
              03: request to get the extended device identification (stream access)
              04: request to get one specific identification object (individual access)
      An exception code 03 is sent back in the response if the Read device ID code is illegal.
      In case of a response that does not fit into a single response, several transactions
      (request/response ) must be done. The Object Id byte gives the identification of the first
      object to obtain. For the first transaction, the client must set the Object Id to 0 to obtain
      the beginning of the device identification data. For the following transactions, the client
      must set the Object Id to the value returned by the server in its previous response.
      Remark : An object is indivisible, therefore any object must ha ve a size consistent with
      the size of transaction response.
[APP] 6.21:
                                                              YES
                                          NO
                   ExceptiCode = 01                                 Object Id OK
                                                                                     YES
                                                      NO
                                                                  Read deviceId Code OK
                               Except.Code = 02                                   YES
                                                                           Request Processing
                                          Except. Code =03
                                                                       Segmentation required
[APP] 6.21:
                                                                                         NO
                                             More follows = FF
                                            Next Object ID = XX
                                                                             More follows = 00
                                                                            Next Object ID = 00
[APP] 6.21, Figure 30:
                         ENTRY

                                      MB Server receives mb_req_pdu

                               NO
                                                  Function code
                                                    supported

                                                              YES
                                          NO
                   ExceptiCode = 01                                 Object Id OK
                                                                                     YES
                                                      NO
                                                                  Read deviceId Code OK
                               Except.Code = 02                                   YES
                                                                           Request Processing
                                          Except. Code =03
                                                                       Segmentation required

                                                                                         NO
                                             More follows = FF
                                            Next Object ID = XX
                                                                             More follows = 00
                                                                            Next Object ID = 00

                                                      MB Server Sends mb_rsp

                       MB Server Sends
                       mb_exception_rsp                             EXIT

                     Figure 30:           Read Device Identification state diagram
-/
/-- Read Device Identification, when the checks passed ([APP] 6.21). -/
def DevIdExecutes (m : DataModel) (code : ReadDevIdCode) (obj : Nat) (r : DevIdResponse) : Prop :=
  match code with
  | .specific =>
      ∃ v, m.deviceObjects obj = some v ∧
        r = { code := .specific, conformity := m.conformity.toNat, moreFollows := false,
              nextObjectId := 0, objects := [(obj, v)] }
  | _ =>
      -- "If the server device is asked for a description level ( readDevice
      -- Code )higher that its conformity level , It must respond in accordance
      -- with its actual conformity level."
      let eff := min code.level m.conformity.level
      -- "If the Object Id does not match any known object, the server responds
      -- as if object 0 were pointed out (restart at the beginning)."
      let known := objCategory obj ≤ eff ∧ (m.deviceObjects obj).isSome
      let start := if known then obj else 0
      let all := streamObjects m eff start
      -- "In case of a response that does not fit into a single response,
      -- several transactions (request/response) must be done"; figure 30
      -- leads "Segmentation required" NO to "More follows = 00". The server sends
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

/- Modbus text (verbatim):
[APP] 6.9:
  6.9     11 (0x0B) Get Comm Event Counter (Serial Line only)
  This function code is used to get a status word and an event count from the remote device's
  communication event counter.
  By fetching the current count before and after a series of messages, a client can determine
  whether the messages were handled normally by the remote device.
  The device’s event counter is incremented once for each successful message completion. It is
  not incremented for exception responses, poll commands, or fetch event counter commands.
  The event counter can be reset by means of the Diagnostics function (code 08), with a sub -
  function of Restart Communications Option (code 00 01) or Clear Counters and Diagnostic
  Register (code 00 0A).
  The normal response contains a two–byte status word, and a two–byte event count. The
  status word will be all ones (FF FF hex) if a previously–issued program command is still being
  processed by the remote device (a busy condition exists). Otherwise, the status word will be
  all zeros.
  Request
           Function code                         1 Byte              0x0B
-/
/-- A two-byte counter after adding `d` ("incremented", [APP] 6.8.1, 6.9).
Past 65535 it may wrap or stay at 65535: the documents do not say. -/
def Bump16 (old d new : Nat) : Prop :=
  new = (old + d) % 65536 ∨ new = min (old + d) 65535

/- Modbus text (verbatim):
[APP] 6.10:
  6.10   12 (0x0C) Get Comm Event Log (Serial Line only)
  This function code is used to get a status word, event count, message count, and a field of
  event bytes from the remote device.
  The status word and event counts are identical to that returned by the Get Communications
  Event Counter function (11, 0B hex).
  The message counter contains the quantity of messages processed by the remote device
  since its last restart, clear counters operation, or power –up. This count is identical to that
  returned by the Diagnostic function (code 08), sub-function Return Bus Message Count (code
  11, 0B hex).
  The event bytes field contains 0-64 bytes, with each byte corresponding to the status of one
  MODBUS send or receive operation for the remote device. The rem ote device enters the
  events into the field in chronological order. Byte 0 is the most recent event. Each new byte
  flushes the oldest byte from the field.
-/
/-- "Each new byte flushes the oldest byte from the field"; "Byte 0 is the
most recent event"; "0-64 bytes" ([APP] 6.10). -/
def pushEvent (e : CommEvent) (log : List CommEvent) : List CommEvent :=
  (e :: log).take 64

/- Modbus text (verbatim):
[APP] 6.10:
  What the Event Bytes Contain
  An event byte returned by the Get Communications Event Log function can be any one of four
  types. The type is defined by bit 7 (the high–order bit) in each byte. It may be further defined
  by bit 6. This is explained below.
          • Remote device MODBUS Receive Event
          The remote device stores this type of event byte when a query message is received. It
          is stored before the remote device processes the message. This event is defined by bit
          7 set to logic ‘1’. The other bits will be set to a logic ‘1’ if the corresponding condition
          is TRUE. The bit layout is:
          Bit      Contents
          0        Not Used
          1        Communication Error
          2        Not Used
          3        Not Used
          4        Character Overrun
[APP] 6.10:
         5         Currently in Listen Only Mode
         6         Broadcast Received
         7         1
         • Remote device MODBUS Send Event
         The remote device stores this type of event byte when it finishes processing a request
         message. It is stored if the remote device returned a normal or exception response, or
         no response. This event is defined by bit 7 set to a logic ‘0’, with bit 6 set to a ‘1’. The
         other bits will be set to a logic ‘1’ if the corresponding condition is TRUE. The bit
         layout is:
         Bit       Contents
         0         Read Exception Sent (Exception Codes 1-3)
         1         Server Abort Exception Sent (Exception Code 4)
         2         Server Busy Exception Sent (Exception Codes 5-6)
         3         Server Program NAK Exception Sent (Exception Code 7)
         4         Write Timeout Error Occurred
         5         Currently in Listen Only Mode
         6         1
         7         0
         • Remote device Entered Listen Only Mode
         The remote device stores this type of event byte when it enters the Listen Only Mode.
         The event is defined by a content of 04 hex.
-/
/-- The Receive Event a server stores "when a query message is received ...
before the remote device processes the message" ([APP] 6.10). On TCP no
message is a broadcast (a directly connected server is addressed by its IP
address, [TCP] 4.4.1.2) and the serial-line conditions Communication Error
and Character Overrun do not occur, so only bit 5, "Currently in Listen Only
Mode", varies. -/
def receiveEvent (s : Server) : CommEvent :=
  .receive false false s.comm.listenOnly false

/- Modbus text (verbatim):
[APP] 6.8.1:
  01 Restart Communications Option
  The remote device serial line port must be initialized and restarted, and all of its
  communications event counters are cleared. If the port is currently in Listen Only Mode, no
  response is returned. This function is the only one that brings the port out of Lis ten Only
  Mode. If the port is not currently in Listen Only Mode, a normal response is returned. This
  occurs before the restart is executed.
  When the remote device receives the request, it attempts a restart and executes its power –up
  confidence tests. Successful completion of the tests will bring the port online.
  A request data field contents of FF 00 hex causes the port’s Communications Event Log to be
  cleared also. Contents of 00 00 leave the log as it was prior to the restart.
         Sub-function            Data Field (Request)     Data Field (Response)
         00 01                   00 00                    Echo Request Data
         00 01                   FF 00                    Echo Request Data
-/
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

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (clear one bit of a 16-bit value, helper).
-/
/-- The diagnostic register with bit `i` cleared. -/
def clearBit16 (r : Nat) (i : Fin 16) : Nat :=
  if r / 2 ^ i.val % 2 = 1 then r - 2 ^ i.val else r

/- Modbus text (verbatim):
[APP] 6.8.1:
  Sub-function code         Name
  Hex        Dec
  00         00             Return Query Data
  01         01             Restart Communications Option
  02         02             Return Diagnostic Register
  03         03             Change ASCII Input Delimiter
  04         04             Force Listen Only Mode
             05.. 09        RESERVED
  0A         10             Clear Counters and Diagnostic Register
  0B         11             Return Bus Message Count
  0C         12             Return Bus Communication Error Count
  0D         13             Return Bus Exception Error Count
  0E         14             Return Server Message Count
  0F         15             Return Server No Response Count
  10         16             Return Server NAK Count
  11         17             Return Server Busy Count
  12         18             Return Bus Character Overrun Count
  13         19             RESERVED
  14         20             Clear Overrun Counter and Flag
  N.A.       21 ... 65535   RESERVED
[APP] 6.8.1:
  20 (14 Hex) Clear Overrun Counter and Flag
  Clears the overrun error counter and reset the error flag.
         Sub-function          Data Field (Request)       Data Field (Response)
         00 14                 00 00                      Echo Request Data
-/
/-- The diagnostic register after Clear Overrun Counter and Flag: the bit
that shows the flag, if the device keeps one, is cleared; the rest stays
([APP] 6.8.1 sub-function 14). -/
def overrunClearedRegister (c : Capabilities) (r : Nat) : Nat :=
  match c.overrunFlagBit with
  | none => r
  | some i => clearBit16 r i

/- Modbus text (verbatim):
[APP] 4.3:
  The distinctions between inputs and outputs, and between bit -addressable and word-
  addressable data items, do not imply any application behavior. It is perfectly acceptable, and
  very common, to regard all four tables as overlaying one another, if this is the most natural
  interpretation on the target machine in question.
  For each of the primary tables, the protocol allows individual selection of 65536 data items,
  and the operations of read or write of those items are designed to span multiple consecutive
  data items up to a data size limit which is dependent on the transaction function code.
  It’s obvious that all the data handled via MODBUS (bits, registers) must be located in device
  application memory. But physical address in memory should not be confused with data
  reference. The only requirement is to link data reference with physical address.
  MODBUS logical reference numbers, which are used in MODBUS funct ions, are unsigned
  integer indices starting at zero.
-/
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

/- Modbus text (verbatim):
[APP] 6.14:
  6.14   20 (0x14) Read File Record
  This function code is used to perform a file record read. All Request Data Lengths are
  provided in terms of number of bytes and all Record Lengths are provided in terms of
  registers.
  A file is an organization of records. Each file contains 10000 records, addressed 0000 to 9999
  decimal or 0X0000 to 0X270F. For example, record 12 is addressed as 12.
  The function can read multiple groups of references. The groups can be separating (non -
  contiguous), but the references within each group must be sequential.
  Each group is defined in a separate ‘sub-request’ field that contains 7 bytes:
       The reference type: 1 byte (must be specified as 6)
       The File number: 2 bytes
       The starting record number within the file: 2 bytes
       The length of the record to be read: 2 bytes.
[APP] 6.15:
  6.15   21 (0x15) Write File Record
  This function code is used to perform a file record write. All Request Data Lengths are
  provided in terms of number of bytes and all Record Lengths are provided in terms of the
  number of 16-bit words.
  A file is an organization of records. Each file contains 10000 records, addressed 0000 to 9999
  decimal or 0X0000 to 0X270F. For example, record 12 is addressed as 12.
  The function can write multiple groups of references. The groups can be separate, i.e. n on–
  contiguous, but the references within each group must be sequential.
  Each group is defined in a separate ‘sub-request’ field that contains 7 bytes plus the data:
           The reference type: 1 byte (must be specified as 6)
           The file number: 2 bytes
           The starting record number within the file: 2 bytes
           The length of the record to be written: 2 bytes
           The data to be written: 2 bytes per register.
-/
/-- The file records a request writes ([APP] 6.15). -/
def Request.fileTargets : Request → Nat → Nat → Prop
  | .writeFileRecord subs, f, r =>
      ∃ sb ∈ subs, sb.fileNumber = f ∧ sb.recordNumber ≤ r ∧ r < sb.recordNumber + sb.data.length
  | _, _, _ => False

/- Modbus text (verbatim):
[APP] 4.3:
  The distinctions between inputs and outputs, and between bit -addressable and word-
  addressable data items, do not imply any application behavior. It is perfectly acceptable, and
  very common, to regard all four tables as overlaying one another, if this is the most natural
  interpretation on the target machine in question.
  For each of the primary tables, the protocol allows individual selection of 65536 data items,
  and the operations of read or write of those items are designed to span multiple consecutive
  data items up to a data size limit which is dependent on the transaction function code.
  It’s obvious that all the data handled via MODBUS (bits, registers) must be located in device
  application memory. But physical address in memory should not be confused with data
  reference. The only requirement is to link data reference with physical address.
  MODBUS logical reference numbers, which are used in MODBUS funct ions, are unsigned
  integer indices starting at zero.
-/
/-- The items a request may change: those it writes and those the device
overlays on them ([APP] 4.3). -/
def Reach (c : Capabilities) (req : Request) (j : Item) : Prop :=
  req.targets j ∨ ∃ t, req.targets t ∧ c.overlay t j

/- Modbus text (verbatim):
[APP] 4.3:
  The distinctions between inputs and outputs, and between bit -addressable and word-
  addressable data items, do not imply any application behavior. It is perfectly acceptable, and
  very common, to regard all four tables as overlaying one another, if this is the most natural
  interpretation on the target machine in question.
  For each of the primary tables, the protocol allows individual selection of 65536 data items,
  and the operations of read or write of those items are designed to span multiple consecutive
  data items up to a data size limit which is dependent on the transaction function code.
  It’s obvious that all the data handled via MODBUS (bits, registers) must be located in device
  application memory. But physical address in memory should not be confused with data
  reference. The only requirement is to link data reference with physical address.
  MODBUS logical reference numbers, which are used in MODBUS funct ions, are unsigned
  integer indices starting at zero.
[APP] 6.18:
  6.18    24 (0x18) Read FIFO Queue
  This function code allows to read the contents of a First-In-First-Out (FIFO) queue of register
  in a remote device. The function returns a count of the registers in the queue, followed by the
  queued data. Up to 32 registers can be read: the count, plus up to 31 queued data registers.
  The queue count register is returned first, followed by the queued data registers.
  The function reads the queue contents, but does not clear them.
  In a normal response, the byte count shows the quantity of bytes to follow, including the
  queue count bytes and value register bytes (but not including the error check field).
  The queue count is the quantity of data registers in the queue (not including the count
  register).
  If the queue count exceeds 31, an exception response is returned with an error code of 03
  (Illegal Data Value).
  Request
           Function code              1 Byte           0x18
           FIFO Pointer Address       2 Bytes          0x0000 to 0xFFFF
-/
/-- The frame rule. The overlay of [APP] 4.3 is that of the primary tables
("It is perfectly acceptable, and very common, to regard all four tables as
overlaying one another") and of the Exception Status outputs (`Item`); a request changes no item outside its reach, no file record it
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

/- Modbus text (verbatim):
[APP] 6.18:
  6.18    24 (0x18) Read FIFO Queue
  This function code allows to read the contents of a First-In-First-Out (FIFO) queue of register
  in a remote device. The function returns a count of the registers in the queue, followed by the
  queued data. Up to 32 registers can be read: the count, plus up to 31 queued data registers.
  The queue count register is returned first, followed by the queued data registers.
  The function reads the queue contents, but does not clear them.
  In a normal response, the byte count shows the quantity of bytes to follow, including the
  queue count bytes and value register bytes (but not including the error check field).
  The queue count is the quantity of data registers in the queue (not including the count
  register).
  If the queue count exceeds 31, an exception response is returned with an error code of 03
  (Illegal Data Value).
  Request
           Function code              1 Byte           0x18
           FIFO Pointer Address       2 Bytes          0x0000 to 0xFFFF
[APP] 6.8:
  6.8   08 (0x08) Diagnostics (Serial Line only)
  MODBUS function code 08 provides a series of tests for checking the communication system
  between a client device and a server, or for checking various internal error conditions within a
  server.
  The function uses a two–byte sub-function code field in the query to define the type of test to
  be performed. The server echoes both the function code and sub -function code in a normal
  response. Some of the diagnostics cause data to be returned from the remote device in the
  data field of a normal response.
  In general, issuing a diagnostic function to a remote device does not affect the running of the
  user program in the remote device. User logic, like discrete and registers, is not accessed by
  the diagnostics. Certain functions can optionally reset error counters in the remote device.
  A server device can, however, be forced into ‘Listen Only Mode’ in which it will monitor the
  messages on the communications system but not respond to them. This can affect the
  outcome of your application program if it depends upon any fu rther exchange of data with the
  remote device. Generally, the mode is forced to remove a malfunctioning remote device from
  the communications system.
[APP] 6.5:
  The normal response is an echo of the request, returned after the coil state has been written.
  Request
          Function code                           1 Byte                     0x05
          Output Address                          2 Bytes                    0x0000 to 0xFFFF
          Output Value                            2 Bytes                    0x0000 or 0xFF00
[APP] 6.8.1:
  11 (0B Hex) Return Bus Message Count
  The response data field returns the quantity of messages that the remote device has detected
  on the communications system since its last restart, clear counters operation, or power –up.
         Sub-function          Data Field (Request)      Data Field (Response)
         00 0B                 00 00                     Total Message Count
[APP] 6.8.1:
  12 (0C Hex) Return Bus Communication Error Count
  The response data field returns the quantity of CRC errors encountered by the remote device
  since its last restart, clear counters operation, or power –up.
          Sub-function             Data Field (Request)    Data Field (Response)
          00 0C                    00 00                   CRC Error Count
[APP] 6.8.1:
  13 (0D Hex) Return Bus Exception Error Count
  The response data field returns the quantity of MODBUS exception responses returned by the
  remote device since its last restart, clear counters operation, or power–up.
  Exception responses are described and listed in section 7 .
         Sub-function            Data Field (Request)     Data Field (Response)
         00 0D                   00 00                    Exception Error Count
  14 (0E Hex) Return Server Message Count
  The response data field returns the quantity of messages addressed to the remote device, or
  broadcast, that the remote device has processed since its last restart, clear counters
  operation, or power–up.
         Sub-function            Data Field (Request)     Data Field (Response)
         00 0E                   00 00                    Server Message Count
[APP] 6.8.1:
  The response data field returns the quantity of messages addressed to the remote device for
  which it has returned no response (neither a normal response nor an exception response),
  since its last restart, clear counters operation, or power –up.
          Sub-function             Data Field (Request)    Data Field (Response)
          00 0F                    00 00                   Server No Response Count
[APP] 6.8.1:
  16 (10 Hex) Return Server NAK Count
  The response data field returns the quantity of messages addressed to the remote device for
  which it returned a Negative Acknowledge (NAK) exception response, since its last restart,
  clear counters operation, or power–up. Exception responses are described and listed in
  section 7 .
         Sub-function          Data Field (Request)    Data Field (Response)
         00 10                 00 00                   Server NAK Count
[APP] 6.8.1:
  17 (11 Hex) Return Server Busy Count
  The response data field returns the quantity of messages addressed to the remote device for
  which it returned a Server Device Busy exception response, since its last restart, clear
  counters operation, or power–up.
         Sub-function          Data Field (Request)    Data Field (Response)
         00 11                 00 00                   Server Device Busy Count
[APP] 6.8.1:
  18 (12 Hex) Return Bus Character Overrun Count
  The response data field returns the quantity of messages addressed to the remote device that
  it could not handle due to a character overrun condition, since it s last restart, clear counters
  operation, or power–up. A character overrun is caused by data characters arriving at the port
  faster than they can be stored, or by the loss of a character due to a hardware malfunction.
          Sub-function          Data Field (Request)      Data Field (Response)
          00 12                 00 00                     Server Character Overrun Count
[APP] 6.10:
  6.10   12 (0x0C) Get Comm Event Log (Serial Line only)
  This function code is used to get a status word, event count, message count, and a field of
  event bytes from the remote device.
  The status word and event counts are identical to that returned by the Get Communications
  Event Counter function (11, 0B hex).
  The message counter contains the quantity of messages processed by the remote device
  since its last restart, clear counters operation, or power –up. This count is identical to that
  returned by the Diagnostic function (code 08), sub-function Return Bus Message Count (code
  11, 0B hex).
  The event bytes field contains 0-64 bytes, with each byte corresponding to the status of one
  MODBUS send or receive operation for the remote device. The rem ote device enters the
  events into the field in chronological order. Byte 0 is the most recent event. Each new byte
  flushes the oldest byte from the field.
[APP] 6.10:
  What the Event Bytes Contain
  An event byte returned by the Get Communications Event Log function can be any one of four
  types. The type is defined by bit 7 (the high–order bit) in each byte. It may be further defined
  by bit 6. This is explained below.
          • Remote device MODBUS Receive Event
          The remote device stores this type of event byte when a query message is received. It
          is stored before the remote device processes the message. This event is defined by bit
          7 set to logic ‘1’. The other bits will be set to a logic ‘1’ if the corresponding condition
          is TRUE. The bit layout is:
          Bit      Contents
          0        Not Used
          1        Communication Error
          2        Not Used
          3        Not Used
          4        Character Overrun
[APP] 6.16:
  6.16       22 (0x16) Mask Write Register
  This function code is used to modify the contents of a specified holding register using a
  combination of an AND mask, an OR mask, and the register's current contents. The function
  can be used to set or clear individual bits in the register.
  The request specifies the holding register to be written, the data to be used as the AND mask,
  and the data to be used as the OR mask. Registers are addressed starting at zero. Therefore
  registers 1-16 are addressed as 0-15.
  The function’s algorithm is:
  Result = (Current Contents AND And_Mask) OR (Or_Mask AND (NOT And_Mask))
  For example:
                                Hex     Binary
  Current Contents=             12      0001 0010
  And_Mask =                    F2      1111 0010
  Or_Mask =                     25      0010 0101
[APP] 6.17:
  6.17    23 (0x17) Read/Write Multiple registers
  This function code performs a combination of one read operation and one write operation in a
  single MODBUS transaction. The write operation is performed before the read.
  Holding registers are addressed starting at zero. Therefore holding registers 1 -16 are
  addressed in the PDU as 0-15.
  The request specifies the starting address and number of holding registers to be read as well
  as the starting address, number of holding registers, and the data to be written. The byte
  count specifies the number of bytes to follow in the write data field.
  The normal response contains the data from the group of registers that were read. The byte
  count field specifies the quantity of bytes to follow in the read data field.
-/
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

/- Modbus text (verbatim):
[APP] 6.9:
  6.9     11 (0x0B) Get Comm Event Counter (Serial Line only)
  This function code is used to get a status word and an event count from the remote device's
  communication event counter.
  By fetching the current count before and after a series of messages, a client can determine
  whether the messages were handled normally by the remote device.
  The device’s event counter is incremented once for each successful message completion. It is
  not incremented for exception responses, poll commands, or fetch event counter commands.
  The event counter can be reset by means of the Diagnostics function (code 08), with a sub -
  function of Restart Communications Option (code 00 01) or Clear Counters and Diagnostic
  Register (code 00 0A).
  The normal response contains a two–byte status word, and a two–byte event count. The
  status word will be all ones (FF FF hex) if a previously–issued program command is still being
  processed by the remote device (a busy condition exists). Otherwise, the status word will be
  all zeros.
  Request
           Function code                         1 Byte              0x0B
-/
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

/- Modbus text (verbatim):
[APP] 6.8.1:
  10 (0A Hex) Clear Counters and Diagnostic Register
  The goal is to clear all counters and the diagnostic register. Counters are also cleared upon
  power–up.
         Sub-function           Data Field (Request)     Data Field (Response)
         00 0A                  00 00                    Echo Request Data
[APP] 6.9:
  6.9     11 (0x0B) Get Comm Event Counter (Serial Line only)
  This function code is used to get a status word and an event count from the remote device's
  communication event counter.
  By fetching the current count before and after a series of messages, a client can determine
  whether the messages were handled normally by the remote device.
  The device’s event counter is incremented once for each successful message completion. It is
  not incremented for exception responses, poll commands, or fetch event counter commands.
  The event counter can be reset by means of the Diagnostics function (code 08), with a sub -
  function of Restart Communications Option (code 00 01) or Clear Counters and Diagnostic
  Register (code 00 0A).
  The normal response contains a two–byte status word, and a two–byte event count. The
  status word will be all ones (FF FF hex) if a previously–issued program command is still being
  processed by the remote device (a busy condition exists). Otherwise, the status word will be
  all zeros.
  Request
           Function code                         1 Byte              0x0B
[APP] 6.8.1:
  20 (14 Hex) Clear Overrun Counter and Flag
  Clears the overrun error counter and reset the error flag.
         Sub-function          Data Field (Request)       Data Field (Response)
         00 14                 00 00                      Echo Request Data
-/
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

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (the outcome of a request: normal, exception or no response).
-/
/-- The outcome of a request. -/
inductive Outcome where
  | normal (r : NormalResponse)
  | exception (c : ExceptionCode)
  /-- No response is sent. -/
  | silent

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (accessor).
-/
def Outcome.isSilent : Outcome → Bool
  | .silent => true
  | _ => false

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (accessor).
-/
def Outcome.isException : Outcome → Bool
  | .exception _ => true
  | _ => false

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (accessor).
-/
/-- The outcome is an exception response with one of `codes`. -/
def Outcome.exceptionIn (out : Outcome) (codes : List ExceptionCode) : Bool :=
  match out with
  | .exception c => decide (c ∈ codes)
  | _ => false

/- Modbus text (verbatim):
[APP] 6.9:
  6.9     11 (0x0B) Get Comm Event Counter (Serial Line only)
  This function code is used to get a status word and an event count from the remote device's
  communication event counter.
  By fetching the current count before and after a series of messages, a client can determine
  whether the messages were handled normally by the remote device.
  The device’s event counter is incremented once for each successful message completion. It is
  not incremented for exception responses, poll commands, or fetch event counter commands.
  The event counter can be reset by means of the Diagnostics function (code 08), with a sub -
  function of Restart Communications Option (code 00 01) or Clear Counters and Diagnostic
  Register (code 00 0A).
  The normal response contains a two–byte status word, and a two–byte event count. The
  status word will be all ones (FF FF hex) if a previously–issued program command is still being
  processed by the remote device (a busy condition exists). Otherwise, the status word will be
  all zeros.
  Request
           Function code                         1 Byte              0x0B
-/
/-- No action was taken: the data, the mode, the busy status, the event
counter ("not incremented for exception responses"), the diagnostic register,
the delimiter and the overrun flag are unchanged. -/
def NoAction (s s' : Server) : Prop :=
  s'.data = s.data ∧ s'.comm.listenOnly = s.comm.listenOnly ∧ s'.comm.busy = s.comm.busy ∧
  s'.comm.eventCounter = s.comm.eventCounter ∧
  s'.comm.diagnosticRegister = s.comm.diagnosticRegister ∧
  s'.comm.asciiDelimiter = s.comm.asciiDelimiter ∧
  s'.comm.overrunFlag = s.comm.overrunFlag

end Modbus

end
