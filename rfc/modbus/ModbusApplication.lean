import ModbusProtoSpec

/-! # Modbus application and connection behavior

State and rules across messages, using the protocol's wire types. Names
remain in `Modbus`; the source coverage table in `ModbusProtoSpec` names
the wire and behavior obligations of the pair.
-/

namespace Modbus

/- Modbus text (verbatim):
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
-/
/-- A stream begins at object zero and continues at the Next Object Id
from the preceding response ([APP] 6.21). The client retains that response
for the same target and access code; individual access has no continuation. -/
def DevIdContinuation (previous : Option DevIdResponse) (code : ReadDevIdCode)
    (objectId : Nat) : Prop :=
  code = .specific ∨
    match previous with
    | none => objectId = 0
    | some r => r.code = code ∧ r.moreFollows = true ∧ objectId = r.nextObjectId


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
[APP] 7:
                                 MODBUS Exception Codes
  Code   Name                                Meaning
  01     ILLEGAL FUNCTION                    The function code received in the query is not an
                                             allowable action for the server. This may be
                                             because the function code is only applicable to
                                             newer devices, and was not implemented in the
                                             unit selected. It could also indicate that the server
                                             is in the wrong state to process a request of this
                                             type, for example because it is unconfigure d and
                                             is being asked to return register values.
  02     ILLEGAL DATA ADDRESS                The data address received in the query is not an
                                             allowable     address    for   the    server.   More
                                             specifically, the combination of reference number
                                             and transfer length is invalid. For a controller with
                                             100 registers, the PDU addresses the first register
                                             as 0, and the last one as 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 4, then this request
                                             will successfully operate (address -wise at least)
                                             on registers 96, 97, 98, 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 5, then this request
                                             will fail with Exception Code 0x02 “Illegal Data
                                             Address” since it attempts to operate on registers
                                             96, 97, 98, 99 and 100, and there is no register
                                             with address 100.
  03     ILLEGAL DATA VALUE                  A value contained in the query data field is not an
                                             allowable value for server. This indicates a fault in
                                             the structure of the remainder of a complex
                                             request, such as that the implied length is
                                             incorrect. It specifically does NOT mean that a
                                             data item submitted for storage in a register has a
                                             value outside the expectation of the application
                                             program, since the MODBUS protocol is unaware
                                             of the significance of any particular value of any
                                             particular register.
  04     SERVER DEVICE FAILURE               An unrecoverable error occurred while the server
                                             was attempting to perform the requested action.
  05     ACKNOWLEDGE                         Specialized use in conjunction with programming
                                             commands.
                                             The server has accepted the request and is
                                             processing it, but a long duration of time will be
                                             required to do so. This response is returned to
                                             prevent a timeout error from occurring in the
                                             client. The client can next issue a Poll Program
                                             Complete message to determine if processing is
                                             completed.
  06     SERVER DEVICE BUSY                  Specialized use in conjunction with programming
                                             commands.
                                             The server is engaged in processing a long–
                                             duration program command. The client should
                                             retransmit the message later when the server is
                                             free.
  08     MEMORY PARITY ERROR                 Specialized use in conjunction with function codes
                                             20 and 21 and reference type 6, to indicate that
                                             the extended file area failed to pass a consistency
                                             check.
                                             The server attempted to read record file, but
                                             detected a parity error in the memory. The client
                                             can retry the request, but service may be required
-/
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
[APP] 6.14:
  The quantity of registers to be read, combined with all other fields in the expected response,
  must not exceed the allowable length of the MODBUS PDU : 253 bytes.
  The normal response is a series of ‘sub-responses’, one for each ‘sub-request’. The byte
  count field is the total combined count of bytes in all ‘sub -responses’. In addition, each ‘sub-
  response’ contains a field that shows its own byte count.
  Request
          Function code                         1 Byte               0x14
          Byte Count                            1 Byte               0x07 to 0xF5 bytes
          Sub-Req. x, Reference Type            1 Byte               06
          Sub-Req. x, File Number               2 Bytes              0x0001 to 0xFFFF
[APP] 6.15:
  The quantity of registers to be written, combined with all other fields in the request, must not
  exceed the allowable length of the MODBUS PDU : 253bytes.
  The normal response is an echo of the request.
  Request
          Function code                               1 Byte               0x15
          Request data length                         1 Byte               0x09 to 0xFB
          Sub-Req. x, Reference Type                  1 Byte               06
          Sub-Req. x, File Number                     2 Bytes              0x0001 to 0xFFFF
          Sub-Req. x, Record Number                   2 Bytes              0x0000 to 0x270F
[APP] 6.15:
          Sub-Req. x, File Number           2 Bytes       0x0001 to 0xFFFF
[APP] 6.13:
  6.13    17 (0x11) Report Server ID (Serial Line only)
  This function code is used to read the description of the type, the current status, and other
  information specific to a remote device.
  The format of a normal response is shown in the following example. The data contents are
  specific to each type of device.
  Request
           Function code                             1 Byte                 0x11
  Response
           Function code                             1 Byte                 0x11
           Byte Count                                1 Byte
           Server ID                                    device
                                                       specific
           Run Indicator Status                      1 Byte                 0x00 = OFF, 0xFF = ON
           Additional Data
  Error
           Error code                                1 Byte                 0x91
           Exception code                            1 Byte                 01 or 04
[APP] 6.21:
  6.21    43 / 14 (0x2B / 0x0E) Read Device Identification
  This function code allows reading the identification and additional information relative to the
  physical and functional description of a remote device, only.
  The Read Device Identification interface is modeled as an address space composed of a set
  of addressable data elements. The data elements are called objects and an object Id identifies
  them.
  The interface consists of 3 categories of objects :
      ▪ Basic Device Identification. All objects of this category are mandatory : VendorName,
         Product code, and revision number.
      ▪ Regular Device Identification. In addition to Basic data objects, the device provides
         additional and optional identification and description data objects. All of the objects of
         this category are defined in the standard but their implementation is optional .
      ▪ Extended Device Identification. In addition to regular data objects, the device provides
         additional and optional identification and description private data about the physical
         device itself. All of these data are device dependent.
[APP] 6.21:
         Object        Object Name / Description                 Type               M/O      category
           Id
          0x00     VendorName                               ASCII String     Mandatory        Basic
          0x01     ProductCode                              ASCII String     Mandatory
          0x02     MajorMinorRevision                       ASCII String     Mandatory
          0x03     VendorUrl                                ASCII String      Optional       Regular
          0x04     ProductName                              ASCII String      Optional
          0x05     ModelName                                ASCII String      Optional
          0x06     UserApplicationName                      ASCII String      Optional
          0x07     Reserved                                                   Optional
           …
          0x7F
          0x80     Private objects may be optionally            device            Optional   Extended
           …       defined.                                   dependant
          0xFF     The range [0x80 – 0xFF] is Product
                   dependant.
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
-/
/-- Invariants the documents put on the data. -/
structure DataModel.WellFormed (m : DataModel) : Prop where
  inputRegs : ∀ a v, m.inputRegisters a = some v → v < 65536
  holdingRegs : ∀ a v, m.holdingRegisters a = some v → v < 65536
  fileRegs : ∀ f r v, m.fileRecords f r = some v → v < 65536
  /-- "Each file contains 10000 records, addressed 0000 to 9999" and the
  request table row "Sub-Req. x, File Number 2 Bytes 0x0001 to 0xFFFF"
  ([APP] 6.14). -/
  fileRange : ∀ f r, (m.fileRecords f r).isSome → 1 ≤ f ∧ f ≤ 0xFFFF ∧ r ≤ 0x270F
  fifoRegs : ∀ p q, m.fifoQueues p = some q → ∀ v ∈ q, v < 65536
  /-- Server ID, then "Run Indicator Status 1 Byte 0x00 = OFF, 0xFF = ON",
  then additional data (the response table of [APP] 6.13). -/
  serverId : ∃ sid run add, sid ≠ [] ∧ (run = 0x00 ∨ run = 0xFF) ∧
    m.serverIdData = sid ++ [run] ++ add
  /-- Report Server ID has one unsegmented response ([APP] 6.13, 4.1). -/
  serverIdSize : 2 + m.serverIdData.length ≤ maxPduLength
  /-- Only defined ids: 0x00-0x06 and the private range 0x80-0xFF; the
  [APP] 6.21 object table has "0x07 Reserved" through 0x7F. -/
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

/- Modbus text (verbatim):
[APP] 6.7:
  6.7     07 (0x07) Read Exception Status (Serial Line only)
  This function code is used to read the contents of eight Exception Status outputs in a remote
  device.
  The function provides a simple method for accessing this information, because the Exception
  Output references are known (no output reference is needed in the function).
  The normal response contains the status of the eight Exception Status outputs. The outputs
  are packed into one data byte, with one bit per output. The statu s of the lowest output
  reference is contained in the least significant bit of the byte.
  The contents of the eight Exception Status outputs are device specific.
  Request
           Function code                            1 Byte                   0x07
-/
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
[APP] 7:
                                 MODBUS Exception Codes
  Code   Name                                Meaning
  01     ILLEGAL FUNCTION                    The function code received in the query is not an
                                             allowable action for the server. This may be
                                             because the function code is only applicable to
                                             newer devices, and was not implemented in the
                                             unit selected. It could also indicate that the server
                                             is in the wrong state to process a request of this
                                             type, for example because it is unconfigure d and
                                             is being asked to return register values.
  02     ILLEGAL DATA ADDRESS                The data address received in the query is not an
                                             allowable     address    for   the    server.   More
                                             specifically, the combination of reference number
                                             and transfer length is invalid. For a controller with
                                             100 registers, the PDU addresses the first register
                                             as 0, and the last one as 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 4, then this request
                                             will successfully operate (address -wise at least)
                                             on registers 96, 97, 98, 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 5, then this request
                                             will fail with Exception Code 0x02 “Illegal Data
                                             Address” since it attempts to operate on registers
                                             96, 97, 98, 99 and 100, and there is no register
                                             with address 100.
  03     ILLEGAL DATA VALUE                  A value contained in the query data field is not an
                                             allowable value for server. This indicates a fault in
                                             the structure of the remainder of a complex
                                             request, such as that the implied length is
                                             incorrect. It specifically does NOT mean that a
                                             data item submitted for storage in a register has a
                                             value outside the expectation of the application
                                             program, since the MODBUS protocol is unaware
                                             of the significance of any particular value of any
                                             particular register.
  04     SERVER DEVICE FAILURE               An unrecoverable error occurred while the server
                                             was attempting to perform the requested action.
  05     ACKNOWLEDGE                         Specialized use in conjunction with programming
                                             commands.
                                             The server has accepted the request and is
                                             processing it, but a long duration of time will be
                                             required to do so. This response is returned to
                                             prevent a timeout error from occurring in the
                                             client. The client can next issue a Poll Program
                                             Complete message to determine if processing is
                                             completed.
  06     SERVER DEVICE BUSY                  Specialized use in conjunction with programming
                                             commands.
                                             The server is engaged in processing a long–
                                             duration program command. The client should
                                             retransmit the message later when the server is
                                             free.
  08     MEMORY PARITY ERROR                 Specialized use in conjunction with function codes
                                             20 and 21 and reference type 6, to indicate that
                                             the extended file area failed to pass a consistency
                                             check.
                                             The server attempted to read record file, but
                                             detected a parity error in the memory. The client
                                             can retry the request, but service may be required
[TCP] 4.4.2.1:
       The MODBUS server can accept to serve simultaneously several MODBUS requests.
       The maximum number of simultaneous MODBUS requests the server can accept is one
       of the main characteristics of a MODBUS server. This number depends on the server
       design and its processing and memory capabilities. This implementation parameter is
       called "NumberMaxOfSeverTransaction" and must be described as one of the
       MODBUS server features. It may have a value from 1 to 16 depending on the device
       capabilities.
-/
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

/- Modbus text (verbatim):
[TCP] 4.4.2.1:
       The MODBUS server can accept to serve simultaneously several MODBUS requests.
       The maximum number of simultaneous MODBUS requests the server can accept is one
       of the main characteristics of a MODBUS server. This number depends on the server
       design and its processing and memory capabilities. This implementation parameter is
       called "NumberMaxOfSeverTransaction" and must be described as one of the
       MODBUS server features. It may have a value from 1 to 16 depending on the device
       capabilities.
-/
/-- "It may have a value from 1 to 16 depending on the device capabilities"
([TCP] 4.4.2.1). -/
structure Capabilities.WellFormed (c : Capabilities) : Prop where
  maxServerTransactions : 1 ≤ c.maxServerTransactions ∧ c.maxServerTransactions ≤ 16

/- Modbus text (verbatim):
[TCP] 4.4.2.1:
       The MODBUS server can accept to serve simultaneously several MODBUS requests.
       The maximum number of simultaneous MODBUS requests the server can accept is one
       of the main characteristics of a MODBUS server. This number depends on the server
       design and its processing and memory capabilities. This implementation parameter is
       called "NumberMaxOfSeverTransaction" and must be described as one of the
       MODBUS server features. It may have a value from 1 to 16 depending on the device
       capabilities.
[TCP] 4.4.2.2:
                                                                   Instantiate a
                                                                   MB Transaction
[APP] 7:
                                 MODBUS Exception Codes
  Code   Name                                Meaning
  01     ILLEGAL FUNCTION                    The function code received in the query is not an
                                             allowable action for the server. This may be
                                             because the function code is only applicable to
                                             newer devices, and was not implemented in the
                                             unit selected. It could also indicate that the server
                                             is in the wrong state to process a request of this
                                             type, for example because it is unconfigure d and
                                             is being asked to return register values.
  02     ILLEGAL DATA ADDRESS                The data address received in the query is not an
                                             allowable     address    for   the    server.   More
                                             specifically, the combination of reference number
                                             and transfer length is invalid. For a controller with
                                             100 registers, the PDU addresses the first register
                                             as 0, and the last one as 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 4, then this request
                                             will successfully operate (address -wise at least)
                                             on registers 96, 97, 98, 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 5, then this request
                                             will fail with Exception Code 0x02 “Illegal Data
                                             Address” since it attempts to operate on registers
                                             96, 97, 98, 99 and 100, and there is no register
                                             with address 100.
  03     ILLEGAL DATA VALUE                  A value contained in the query data field is not an
                                             allowable value for server. This indicates a fault in
                                             the structure of the remainder of a complex
                                             request, such as that the implied length is
                                             incorrect. It specifically does NOT mean that a
                                             data item submitted for storage in a register has a
                                             value outside the expectation of the application
                                             program, since the MODBUS protocol is unaware
                                             of the significance of any particular value of any
                                             particular register.
  04     SERVER DEVICE FAILURE               An unrecoverable error occurred while the server
                                             was attempting to perform the requested action.
  05     ACKNOWLEDGE                         Specialized use in conjunction with programming
                                             commands.
                                             The server has accepted the request and is
                                             processing it, but a long duration of time will be
                                             required to do so. This response is returned to
                                             prevent a timeout error from occurring in the
                                             client. The client can next issue a Poll Program
                                             Complete message to determine if processing is
                                             completed.
  06     SERVER DEVICE BUSY                  Specialized use in conjunction with programming
                                             commands.
                                             The server is engaged in processing a long–
                                             duration program command. The client should
                                             retransmit the message later when the server is
                                             free.
  08     MEMORY PARITY ERROR                 Specialized use in conjunction with function codes
                                             20 and 21 and reference type 6, to indicate that
                                             the extended file area failed to pass a consistency
                                             check.
                                             The server attempted to read record file, but
                                             detected a parity error in the memory. The client
                                             can retry the request, but service may be required
-/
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

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (the items of a range of a table, helper).
-/
/-- The items `start, start+1, ..., start+qty-1` of a table, if all exist. -/
def readRange {α : Type} (t : Nat → Option α) (start qty : Nat) : Option (List α) :=
  (List.range qty).mapM fun i => t (start + i)

/- Modbus text (verbatim):
[APP] 4.4:
  The MODBUS application protocol defines precisely PDU addressing rules.
                   In a MODBUS PDU each data is addressed from 0 to 65535.
  It also defines clearly a MODBUS data model composed of 4 blocks that comprises several
  elements numbered from 1 to n.
    In the MODBUS data Model each element within a data block is numbered from 1 to n.
  Afterwards the MODBUS data model has to be bound to the device application ( IEC -61131
  object, or other application model).
  The pre-mapping between the MODBUS data model and the device application is totally
  vendor device specific.
[APP] 6.1:
                                                                               YES
                                  ExceptionCode = 03
                                                          NO                      Starting Address == OK
                                                                                            AND
                                                                       Starting Address + Quantity of Outputs == OK
[APP] 6.11:
                                                                             YES
                                ExceptionCode = 03
                                                        NO                      Starting Address == OK
                                                                                          AND
                                                                     Starting Address + Quantity of Outputs == OK
[APP] 6.1, Figure 11:
                          ENTRY

                                          MB Server receives mb_req_pdu

                                NO
                                                  Function code
                                                    supported

                                                               YES
                     ExceptionCode = 01
                                            NO
                                                        0x0001 ≤ Quantity of Outputs ≤ 0x07D0

                                                                               YES
                                  ExceptionCode = 03
                                                          NO                      Starting Address == OK
                                                                                            AND
                                                                       Starting Address + Quantity of Outputs == OK

                                                                                                YES
                                               ExceptionCode = 02
                                                                                     Request Processing

                                                                          NO
                                                                                       ReadDiscreteOutputs == OK

                                                                                                          YES
                                                               ExceptionCode = 04
                                                                                         MB Server Sends mb_rsp

                           MB Server Sends mb_exception_rsp                                         EXIT

                                     Figure 11:                Read Coils state diagram
-/
/-- Every item of `start .. start+qty-1` exists. An address range ends at
65535 ([APP] 4.4: "In a MODBUS PDU each data is addressed from 0 to
65535"). This is the box "Starting Address == OK AND Starting Address +
Quantity of Outputs == OK" of [APP] figure 11 (of Inputs, of Registers in
figures 12-14, 21, 22, 27). -/
def RangeExists {α : Type} (t : Nat → Option α) (start qty : Nat) : Prop :=
  start + qty ≤ 65536 ∧ ∀ i, i < qty → (t (start + i)).isSome

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (the items of a range hold given values, helper).
-/
/-- After a write, item `start + i` holds `vals[i]`. -/
def Written {α : Type} (t : Nat → Option α) (start : Nat) (vals : List α) : Prop :=
  ∀ i, i < vals.length → t (start + i) = vals[i]?

/- Modbus text (verbatim):
[APP] 6.14, Figure 24:
                   ENTRY

                                  MB Server receives mb_req_pdu

                         NO
                                          Function code
                                            supported

                                                        YES
             ExceptionCode = 01
                                    NO
                                                0x07 ≤ Byte Count ≤ 0xF5
                                                                                                    For each Sub-Req

                                                                       YES

                           ExceptionCode = 03                            Reference Type == OK
                                                                                  AND
                                                  NO                       File Number == OK
                                                                                  AND
                                                                          Record number == OK
                                                                                  AND
                                                                Starting Address + Register length == OK

                                                                                        YES
                                       ExceptionCode = 02
                                                                             Request Processing

                                                                  NO
                                                                               ReadGeneralReference == OK

                                                       ExceptionCode = 04                         YES

                                                                                MB Server Sends mb_rsp

                   MB Server Sends mb_exception_rsp                                        EXIT

                              Figure 24:           Read File Record state diagram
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
/-- The sub-request checks of [APP] figures 24 and 25: the boxes Reference
Type == OK, File Number == OK, Record number == OK and Starting Address +
Register length == OK, with exception 02. -/
def FileSubOk (m : DataModel) (refType : Byte) (file recNo len : Nat) : Prop :=
  refType.val = 6 ∧ 1 ≤ file ∧ file ≤ 0xFFFF ∧ recNo ≤ 0x270F ∧ recNo + len ≤ 10000 ∧
  ∀ i, i < len → (m.fileRecords file (recNo + i)).isSome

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
-/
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
-/
/-- Exception 03 checks that need the server ([APP] 6.18 "If the queue count
exceeds 31, an exception response is returned with an error code of 03";
6.21 individual access on a device whose conformity level is stream access
only: the Read Device ID code is illegal for it). -/
def ValueOk (m : DataModel) : Request → Prop
  | .readFifoQueue p => ∀ q, m.fifoQueues p = some q → q.length ≤ 31
  | .readDeviceIdentification .specific _ => m.conformity.individual = true
  | _ => True

/- Modbus text (verbatim):
[APP] 6.8.2:
                                       NO             Function code supported
                                                                AND
                                                     Subfunction code supported
-/
/-- A sub-function or MEI type the device does not support: "Function code
supported AND Subfunction code supported" ([APP] figure 18), exception 01. -/
def SubUnsupported (c : Capabilities) : Request → Prop
  | .diagnostics d => c.supportsDiag d.sub = false
  | .canopenGeneralReference _ => c.supportsMei 0x0D = false
  | .readDeviceIdentification .. => c.supportsMei 0x0E = false
  | _ => False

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
-/
/-- The objects a stream access returns, in the device's enumeration,
beginning at the requested object and restricted to the effective
identification category ([APP] 6.21). -/
def streamObjects (m : DataModel) (eff start : Nat) : List (Nat × Bytes) :=
  let objects := m.objectOrder.filterMap fun id =>
    if objCategory id ≤ eff then (m.deviceObjects id).map (id, ·) else none
  objects.dropWhile (fun o => o.1 != start)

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

/- Modbus text (verbatim):
[APP] 7:
                                 MODBUS Exception Codes
  Code   Name                                Meaning
  01     ILLEGAL FUNCTION                    The function code received in the query is not an
                                             allowable action for the server. This may be
                                             because the function code is only applicable to
                                             newer devices, and was not implemented in the
                                             unit selected. It could also indicate that the server
                                             is in the wrong state to process a request of this
                                             type, for example because it is unconfigure d and
                                             is being asked to return register values.
  02     ILLEGAL DATA ADDRESS                The data address received in the query is not an
                                             allowable     address    for   the    server.   More
                                             specifically, the combination of reference number
                                             and transfer length is invalid. For a controller with
                                             100 registers, the PDU addresses the first register
                                             as 0, and the last one as 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 4, then this request
                                             will successfully operate (address -wise at least)
                                             on registers 96, 97, 98, 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 5, then this request
                                             will fail with Exception Code 0x02 “Illegal Data
                                             Address” since it attempts to operate on registers
                                             96, 97, 98, 99 and 100, and there is no register
                                             with address 100.
  03     ILLEGAL DATA VALUE                  A value contained in the query data field is not an
                                             allowable value for server. This indicates a fault in
                                             the structure of the remainder of a complex
                                             request, such as that the implied length is
                                             incorrect. It specifically does NOT mean that a
                                             data item submitted for storage in a register has a
                                             value outside the expectation of the application
                                             program, since the MODBUS protocol is unaware
                                             of the significance of any particular value of any
                                             particular register.
  04     SERVER DEVICE FAILURE               An unrecoverable error occurred while the server
                                             was attempting to perform the requested action.
  05     ACKNOWLEDGE                         Specialized use in conjunction with programming
                                             commands.
                                             The server has accepted the request and is
                                             processing it, but a long duration of time will be
                                             required to do so. This response is returned to
                                             prevent a timeout error from occurring in the
                                             client. The client can next issue a Poll Program
                                             Complete message to determine if processing is
                                             completed.
  06     SERVER DEVICE BUSY                  Specialized use in conjunction with programming
                                             commands.
                                             The server is engaged in processing a long–
                                             duration program command. The client should
                                             retransmit the message later when the server is
                                             free.
  08     MEMORY PARITY ERROR                 Specialized use in conjunction with function codes
                                             20 and 21 and reference type 6, to indicate that
                                             the extended file area failed to pass a consistency
                                             check.
                                             The server attempted to read record file, but
                                             detected a parity error in the memory. The client
                                             can retry the request, but service may be required
-/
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

/- Modbus text (verbatim):
[TCP] 4.4.2.2, Figure 16:
                                          Parse the
                                          MBAP header

             MB Indication    [Error on MBAP ]            [MBAP OK]
             discarded

                                                                   Instantiate a
                                                                   MB Transaction

                                          [No Transaction available]             [Transaction available]

                                                                                     Parse The MB
                                                                                     PDU

                                                                       [Error on MB PDU]
                                                 MB Transaction
                                                 refused
                                                                                                 [OK]

                                                                                       MB Transaction
                                                                                       accepted

                      Figure 16: MODBUS PDU Checking activity diagram
-/
/-- Errors that get no response: an empty or over-long PDU fails the MBAP
check and is discarded ([TCP] figure 16). Every other error is answered:
an invalid function code gets 01 ([TCP] 4.4.2.2). -/
def RequestError.unanswered : RequestError → Bool
  | .empty | .pduTooLong => true
  | _ => false

/- Modbus text (verbatim):
[APP] 4.5:
                                                                              Execute MB
                                                                              function
[APP] 4.5:
                                    ExceptionCode = 4, 5, 6       [invalid]
[APP] 7:
                                 MODBUS Exception Codes
  Code   Name                                Meaning
  01     ILLEGAL FUNCTION                    The function code received in the query is not an
                                             allowable action for the server. This may be
                                             because the function code is only applicable to
                                             newer devices, and was not implemented in the
                                             unit selected. It could also indicate that the server
                                             is in the wrong state to process a request of this
                                             type, for example because it is unconfigure d and
                                             is being asked to return register values.
  02     ILLEGAL DATA ADDRESS                The data address received in the query is not an
                                             allowable     address    for   the    server.   More
                                             specifically, the combination of reference number
                                             and transfer length is invalid. For a controller with
                                             100 registers, the PDU addresses the first register
                                             as 0, and the last one as 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 4, then this request
                                             will successfully operate (address -wise at least)
                                             on registers 96, 97, 98, 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 5, then this request
                                             will fail with Exception Code 0x02 “Illegal Data
                                             Address” since it attempts to operate on registers
                                             96, 97, 98, 99 and 100, and there is no register
                                             with address 100.
  03     ILLEGAL DATA VALUE                  A value contained in the query data field is not an
                                             allowable value for server. This indicates a fault in
                                             the structure of the remainder of a complex
                                             request, such as that the implied length is
                                             incorrect. It specifically does NOT mean that a
                                             data item submitted for storage in a register has a
                                             value outside the expectation of the application
                                             program, since the MODBUS protocol is unaware
                                             of the significance of any particular value of any
                                             particular register.
  04     SERVER DEVICE FAILURE               An unrecoverable error occurred while the server
                                             was attempting to perform the requested action.
  05     ACKNOWLEDGE                         Specialized use in conjunction with programming
                                             commands.
                                             The server has accepted the request and is
                                             processing it, but a long duration of time will be
                                             required to do so. This response is returned to
                                             prevent a timeout error from occurring in the
                                             client. The client can next issue a Poll Program
                                             Complete message to determine if processing is
                                             completed.
  06     SERVER DEVICE BUSY                  Specialized use in conjunction with programming
                                             commands.
                                             The server is engaged in processing a long–
                                             duration program command. The client should
                                             retransmit the message later when the server is
                                             free.
  08     MEMORY PARITY ERROR                 Specialized use in conjunction with function codes
                                             20 and 21 and reference type 6, to indicate that
                                             the extended file area failed to pass a consistency
                                             check.
                                             The server attempted to read record file, but
                                             detected a parity error in the memory. The client
                                             can retry the request, but service may be required
[APP] 6.8.1:
  04 Force Listen Only Mode
  Forces the addressed remote device to its Listen Only Mode for M ODBUS communications.
  This isolates it from the other devices on the network, allowing them to continue
  communicating without interruption from the addressed remote device. No response is
  returned.
  When the remote device enters its Listen Only Mode, all ac tive communication controls are
  turned off. The Ready watchdog timer is allowed to expire, locking the controls off. While the
  device is in this mode, any MODBUS messages addressed to it or broadcast are monitored,
  but no actions will be taken and no responses will be sent.
  The only function that will be processed after the mode is entered will be the Restart
  Communications Option function (function code 8, sub -function 1).
         Sub-function           Data Field (Request)     Data Field (Response)
         00 04                  00 00                    No Response Returned
-/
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
       -- [APP] 7: "If the server device receives the request without a
       -- communication error, and can handle the query normally, it returns a
       -- normal response." ... "If the server receives the request without a
       -- communication error, but cannot handle it (for example, if the request
       -- is to read a non–existent output or register), the server will return
       -- an exception response informing the client of the nature of the
       -- error." A user-defined or CANopen request is answered like any other.
       | .silent => False)
  | _ =>
      (∃ r, out = .normal r ∧ Executes s req s' r ∧ CommEffect s req s' ∧
         ∃ pdu, EncodesResponse req (.normal r) pdu) ∨
      -- "Forces the addressed remote device to its Listen Only Mode ... No
      -- response is returned."
      (req = .diagnostics .forceListenOnly ∧ out = .silent ∧ s'.data = s.data ∧
         CommEffect s req s') ∨
      failure

/- Modbus text (verbatim):
[APP] 4.5, Figure 9:
                                               Wait for a MB
                                               indication                           [Receive MB indication]

                                                                       Validate function
                                                                       code

                                                               [invalid]
                                      ExeptionCode = 1

                                                                                     [valid]

                                                                              Validate data
                                                                              Address

                                      ExceptionCode = 2        [invalid]

                                                                                    [valid]

                                                                             Validate data
                                                                             value

                                                                 [invalid]
                                      ExceptionCode = 3

                                                                                      [valid]

                                                                              Execute MB
                                                                              function

                                    ExceptionCode = 4, 5, 6       [invalid]

                                                                                     [valid]
                   Send Modbus
                    Exception
                                                                           Send Modbus
                     Response
                                                                           Response

                         Figure 9   MODBUS Transaction state diagram
-/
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

/- Modbus text (verbatim):
[APP] 4.5:
                                                                       Validate function
                                                                       code
[TCP] 4.4.2.2:
       Then the MODBUS PDU is parsed. The function code is first controlled :
       • in case of invalidity a MODBUS exception response is built (Exception code 1 : Invalid
            function).
       • If the function code is accepted, the server initiates the "MODBUS Service
            processing" activity.
[APP] 7:
                                 MODBUS Exception Codes
  Code   Name                                Meaning
  01     ILLEGAL FUNCTION                    The function code received in the query is not an
                                             allowable action for the server. This may be
                                             because the function code is only applicable to
                                             newer devices, and was not implemented in the
                                             unit selected. It could also indicate that the server
                                             is in the wrong state to process a request of this
                                             type, for example because it is unconfigure d and
                                             is being asked to return register values.
  02     ILLEGAL DATA ADDRESS                The data address received in the query is not an
                                             allowable     address    for   the    server.   More
                                             specifically, the combination of reference number
                                             and transfer length is invalid. For a controller with
                                             100 registers, the PDU addresses the first register
                                             as 0, and the last one as 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 4, then this request
                                             will successfully operate (address -wise at least)
                                             on registers 96, 97, 98, 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 5, then this request
                                             will fail with Exception Code 0x02 “Illegal Data
                                             Address” since it attempts to operate on registers
                                             96, 97, 98, 99 and 100, and there is no register
                                             with address 100.
  03     ILLEGAL DATA VALUE                  A value contained in the query data field is not an
                                             allowable value for server. This indicates a fault in
                                             the structure of the remainder of a complex
                                             request, such as that the implied length is
                                             incorrect. It specifically does NOT mean that a
                                             data item submitted for storage in a register has a
                                             value outside the expectation of the application
                                             program, since the MODBUS protocol is unaware
                                             of the significance of any particular value of any
                                             particular register.
  04     SERVER DEVICE FAILURE               An unrecoverable error occurred while the server
                                             was attempting to perform the requested action.
  05     ACKNOWLEDGE                         Specialized use in conjunction with programming
                                             commands.
                                             The server has accepted the request and is
                                             processing it, but a long duration of time will be
                                             required to do so. This response is returned to
                                             prevent a timeout error from occurring in the
                                             client. The client can next issue a Poll Program
                                             Complete message to determine if processing is
                                             completed.
  06     SERVER DEVICE BUSY                  Specialized use in conjunction with programming
                                             commands.
                                             The server is engaged in processing a long–
                                             duration program command. The client should
                                             retransmit the message later when the server is
                                             free.
  08     MEMORY PARITY ERROR                 Specialized use in conjunction with function codes
                                             20 and 21 and reference type 6, to indicate that
                                             the extended file area failed to pass a consistency
                                             check.
                                             The server attempted to read record file, but
                                             detected a parity error in the memory. The client
                                             can retry the request, but service may be required
-/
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

/- Modbus text (verbatim):
[APP] 6.8.1:
  04 Force Listen Only Mode
  Forces the addressed remote device to its Listen Only Mode for M ODBUS communications.
  This isolates it from the other devices on the network, allowing them to continue
  communicating without interruption from the addressed remote device. No response is
  returned.
  When the remote device enters its Listen Only Mode, all ac tive communication controls are
  turned off. The Ready watchdog timer is allowed to expire, locking the controls off. While the
  device is in this mode, any MODBUS messages addressed to it or broadcast are monitored,
  but no actions will be taken and no responses will be sent.
  The only function that will be processed after the mode is entered will be the Restart
  Communications Option function (function code 8, sub -function 1).
         Sub-function           Data Field (Request)     Data Field (Response)
         00 04                  00 00                    No Response Returned
-/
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
/-- The PDU was a Restart Communications Option that took effect: it was
answered normally, or it brought the port out of Listen Only Mode
([APP] 6.8.1 sub-function 01). -/
def Restarted (s : Server) (pdu : Bytes) (out : Outcome) (s' : Server) (cl : Bool) : Prop :=
  decodeRequest pdu = .ok (.diagnostics (.restartCommunications cl)) ∧
  (out = .normal (.diagnostics (.restartCommunications cl)) ∨
   (s.comm.listenOnly = true ∧ s'.comm.listenOnly = false))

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
  04 Force Listen Only Mode
  Forces the addressed remote device to its Listen Only Mode for M ODBUS communications.
  This isolates it from the other devices on the network, allowing them to continue
  communicating without interruption from the addressed remote device. No response is
  returned.
  When the remote device enters its Listen Only Mode, all ac tive communication controls are
  turned off. The Ready watchdog timer is allowed to expire, locking the controls off. While the
  device is in this mode, any MODBUS messages addressed to it or broadcast are monitored,
  but no actions will be taken and no responses will be sent.
  The only function that will be processed after the mode is entered will be the Restart
  Communications Option function (function code 8, sub -function 1).
         Sub-function           Data Field (Request)     Data Field (Response)
         00 04                  00 00                    No Response Returned
-/
/-- The message entered Listen Only Mode ([APP] 6.8.1 sub-function 04). -/
def Entered (s s' : Server) : Prop :=
  s.comm.listenOnly = false ∧ s'.comm.listenOnly = true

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
[APP] 6.8.1:
  10 (0A Hex) Clear Counters and Diagnostic Register
  The goal is to clear all counters and the diagnostic register. Counters are also cleared upon
  power–up.
         Sub-function           Data Field (Request)     Data Field (Response)
         00 0A                  00 00                    Echo Request Data
-/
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

/- Modbus text (verbatim):
[APP] 6.8.1:
  11 (0B Hex) Return Bus Message Count
  The response data field returns the quantity of messages that the remote device has detected
  on the communications system since its last restart, clear counters operation, or power –up.
         Sub-function          Data Field (Request)      Data Field (Response)
         00 0B                 00 00                     Total Message Count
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
-/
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
  11 (0B Hex) Return Bus Message Count
  The response data field returns the quantity of messages that the remote device has detected
  on the communications system since its last restart, clear counters operation, or power –up.
         Sub-function          Data Field (Request)      Data Field (Response)
         00 0B                 00 00                     Total Message Count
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
/-- Each counter after a message: incremented by its delta, or, when the
message cleared it, zero or the message's own delta. -/
def CounterStep (s : Server) (pdu : Bytes) (out : Outcome) (s' : Server) : Prop :=
  ∀ c, ∃ d, CountDelta s pdu out s' c d ∧
    ((CounterCleared s pdu out s' c ∧ (s'.comm.counters c = 0 ∨ s'.comm.counters c = d)) ∨
     (¬ CounterCleared s pdu out s' c ∧ Bump16 (s.comm.counters c) d (s'.comm.counters c)))

/- Modbus text (verbatim):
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

/- Modbus text (verbatim):
[APP] 6.10:
         • Remote device Initiated Communication Restart
         The remote device stores this type of event byte when its communications port is
         restarted. The remote device can be restarted by the Diagnostics function (code 08),
         with sub-function Restart Communications Option (code 00 01).
         That function also places the remote device into a ‘Continue on Error’ or ‘Stop on
         Error’ mode. If the remote device is placed into ‘Continue on Error’ mode, the event
         byte is added to the existing event log. If the remote device is placed into ‘Stop on
         Error’ mode, the byte is added to the log and the rest of the log is cleared to zeros.
         The event is defined by a content of zero.
-/
/-- The log after a restart event ([APP] 6.8.1 sub-function 01, [APP] 6.10):
with data FF 00 the log is cleared, the restart byte stored or not; with
00 00 the log is left as it was or the restart byte is added ("Continue on
Error"); in "Stop on Error" mode "the byte is added to the log and the rest
of the log is cleared to zeros". -/
def RestartLog (clearLog : Bool) (log log' : List CommEvent) : Prop :=
  let zeros := pushEvent .restart (log.map fun _ => CommEvent.restart)
  if clearLog then log' = [] ∨ log' = [.restart] ∨ log' = zeros
  else log' = log ∨ log' = pushEvent .restart log ∨ log' = zeros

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
/-- Invariants of the communication state: 16-bit counters and register,
"The event bytes field contains 0-64 bytes" ([APP] 6.8.1, 6.9, 6.10). -/
structure CommState.WellFormed (c : CommState) : Prop where
  eventCounter : c.eventCounter < 65536
  diagnosticRegister : c.diagnosticRegister < 65536
  counters : ∀ k, c.counters k < 65536
  eventLog : c.eventLog.length ≤ 64

/- Modbus text (verbatim):
[TCP] 4.4.2.1:
       The MODBUS server can accept to serve simultaneously several MODBUS requests.
       The maximum number of simultaneous MODBUS requests the server can accept is one
       of the main characteristics of a MODBUS server. This number depends on the server
       design and its processing and memory capabilities. This implementation parameter is
       called "NumberMaxOfSeverTransaction" and must be described as one of the
       MODBUS server features. It may have a value from 1 to 16 depending on the device
       capabilities.
[APP] 6.21:
  6.21    43 / 14 (0x2B / 0x0E) Read Device Identification
  This function code allows reading the identification and additional information relative to the
  physical and functional description of a remote device, only.
  The Read Device Identification interface is modeled as an address space composed of a set
  of addressable data elements. The data elements are called objects and an object Id identifies
  them.
  The interface consists of 3 categories of objects :
      ▪ Basic Device Identification. All objects of this category are mandatory : VendorName,
         Product code, and revision number.
      ▪ Regular Device Identification. In addition to Basic data objects, the device provides
         additional and optional identification and description data objects. All of the objects of
         this category are defined in the standard but their implementation is optional .
      ▪ Extended Device Identification. In addition to regular data objects, the device provides
         additional and optional identification and description private data about the physical
         device itself. All of these data are device dependent.
-/
/-- The data and communication invariants hold at every server boundary
([APP] 4.3, 6.8-6.21). Occupied transactions cannot exceed the advertised
capacity ([TCP] 4.4.2.1-4.4.2.2). A device that implements the Read Device
Identification interface (function 43 with MEI type 14) holds the three
Basic objects 0x00-0x02, which [APP] 6.21 makes mandatory for that
interface; a device without it need hold none. -/
def Server.WellFormed (s : Server) : Prop :=
  s.caps.WellFormed ∧ s.data.WellFormed ∧ s.comm.WellFormed ∧
  s.openTransactions ≤ s.caps.maxServerTransactions ∧
  (s.caps.supportsFunction 0x2B = true ∧ s.caps.supportsMei 0x0E = true →
    ∀ i, i ≤ 2 → (s.data.deviceObjects i).isSome) ∧
  -- The optional diagnostic bit actually represents the flag ([APP] 6.8.1).
  match s.caps.overrunFlagBit with
  | none => True
  | some i => s.comm.diagnosticRegister / 2 ^ i.val % 2 =
      (if s.comm.overrunFlag then 1 else 0)

/- Modbus text (verbatim):
[APP] 6.8.1:
  03 Change ASCII Input Delimiter
  The character ‘CHAR’ passed in the request data field becomes the end of message delimiter
  for future messages (replacing the default LF character). This function is useful in cases of a
  Line Feed is not required at the end of ASCII messages.
          Sub-function          Data Field (Request)    Data Field (Response)
          00 03                 CHAR 00                 Echo Request Data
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
/-- At power-up the counters are cleared and the ASCII delimiter defaults
to LF ([APP] 6.8.1 sub-functions 03 and 0A, 6.9). A new server has no
instantiated TCP transactions ([TCP] 4.4.2.1-4.4.2.2). Other initial device
properties remain subject to their ordinary invariants. -/
def ServerInitial (s : Server) : Prop :=
  s.WellFormed ∧ s.openTransactions = 0 ∧ s.comm.eventCounter = 0 ∧
  (∀ counter, s.comm.counters counter = 0) ∧ s.comm.asciiDelimiter = 0x0A

/- Modbus text (verbatim):
[TCP] 4.4.1.2:
                                [No Transaction available]
[TCP] 4.4.2.2:
                                          [No Transaction available]             [Transaction available]
-/
/-- No transaction is available: the other requests the server is serving
hold all `NumberMaxOfSeverTransaction` of them ([TCP] 4.4.2.1, figure 16
"[No Transaction available]"). -/
abbrev NoTransactionFree (s : Server) : Prop :=
  s.caps.maxServerTransactions ≤ s.openTransactions

/- Modbus text (verbatim):
[TCP] 4.4.2.2:
       In case of no more transactions available, the server builds a MODBUS exception
       response (Exception code 6 : Server Busy).
-/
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

/- Modbus text (verbatim):
[TCP] 4.4.1.2:
                                             [Transaction available]
[TCP] 4.4.2.2:
                                          [No Transaction available]             [Transaction available]
-/
/-- Another request's indication passed the MBAP check and instantiated a
transaction while a free one was left ([TCP] figure 16 "[Transaction
available]"); it holds it until its response. Nothing else changes. -/
def TransactionInstantiated (s s' : Server) : Prop :=
  s.WellFormed ∧ s'.WellFormed ∧
  s.openTransactions < s.caps.maxServerTransactions ∧
  s' = { s with openTransactions := s.openTransactions + 1 }

/- Modbus text (verbatim):
[TCP] 4.4.2.5:
         Then the MODBUS response must be returned to the right MODBUS Client using the
         TCP connection memorized in the transaction context. When the response is sent, the
         transaction context must be free.
-/
/-- A request served at the same time sent its response and released its
transaction. Nothing else changes. -/
def TransactionReleased (s s' : Server) : Prop :=
  s.WellFormed ∧ s'.WellFormed ∧
  0 < s.openTransactions ∧ s' = { s with openTransactions := s.openTransactions - 1 }

/- Modbus text (verbatim):
[APP] 6.7:
  6.7     07 (0x07) Read Exception Status (Serial Line only)
  This function code is used to read the contents of eight Exception Status outputs in a remote
  device.
  The function provides a simple method for accessing this information, because the Exception
  Output references are known (no output reference is needed in the function).
  The normal response contains the status of the eight Exception Status outputs. The outputs
  are packed into one data byte, with one bit per output. The statu s of the lowest output
  reference is contained in the least significant bit of the byte.
  The contents of the eight Exception Status outputs are device specific.
  Request
           Function code                            1 Byte                   0x07
-/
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

/- Modbus text (verbatim):
[APP] 7:
  7   MODBUS Exception Responses
  When a client device sends a request to a server device it expects a normal response. One
  of four possible events can occur from the client’s query:
      • If the server device receives the request without a communication error, and can
          handle the query normally, it returns a normal response.
      • If the server does not receive the request due to a communication error, no response
          is returned. The client program will eventually process a timeout condition for the
          request.
      • If the server receives the request, but detects a communication error (parity, LRC,
          CRC, ...), no response is returned. The client program will eventually process a
          timeout condition for the request.
      • If the server receives the request without a communication error, but cannot handl e it
          (for example, if the request is to read a non–existent output or register), the server
          will return an exception response informing the client of the nature of the error.
-/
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
  11 (0B Hex) Return Bus Message Count
  The response data field returns the quantity of messages that the remote device has detected
  on the communications system since its last restart, clear counters operation, or power –up.
         Sub-function          Data Field (Request)      Data Field (Response)
         00 0B                 00 00                     Total Message Count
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

/- Modbus text (verbatim):
[APP] 7:
  7   MODBUS Exception Responses
  When a client device sends a request to a server device it expects a normal response. One
  of four possible events can occur from the client’s query:
      • If the server device receives the request without a communication error, and can
          handle the query normally, it returns a normal response.
      • If the server does not receive the request due to a communication error, no response
          is returned. The client program will eventually process a timeout condition for the
          request.
      • If the server receives the request, but detects a communication error (parity, LRC,
          CRC, ...), no response is returned. The client program will eventually process a
          timeout condition for the request.
      • If the server receives the request without a communication error, but cannot handl e it
          (for example, if the request is to read a non–existent output or register), the server
          will return an exception response informing the client of the nature of the error.
-/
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


/- Modbus text (verbatim):
[TCP] 4.4.2.5:
       The MODBUS response PDU must be prefixed with the MBAP header which is built
       using data memorized in the transaction context.
           • Unit Identifier
             The Unit Identifier is copied as it was given within the received MODBUS request
             and memorized in the transaction context.
-/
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

/- Modbus text (verbatim):
[TCP] 4.4.2.2:
         The MODBUS PDU Checking function consists of first parsing the MBAP Header. The
         Protocol Identifier field has to be checked :
  •   If it is different from MODBUS protocol type, the indication is simply discarded.
  •   If it is correct (= MODBUS protocol type; value 0x00), a MODBUS transaction is
      instantiated.
[TCP] 4.4.2.2, Figure 16:
                                          Parse the
                                          MBAP header

             MB Indication    [Error on MBAP ]            [MBAP OK]
             discarded

                                                                   Instantiate a
                                                                   MB Transaction

                                          [No Transaction available]             [Transaction available]

                                                                                     Parse The MB
                                                                                     PDU

                                                                       [Error on MB PDU]
                                                 MB Transaction
                                                 refused
                                                                                                 [OK]

                                                                                       MB Transaction
                                                                                       accepted

                      Figure 16: MODBUS PDU Checking activity diagram
-/
/-- The server over TCP. "The Protocol Identifier field has to be checked :
If it is different from MODBUS protocol type, the indication is simply
discarded" ([TCP] 4.4.2.2). A gateway discards the non-significant Unit
Identifier 0xFF instead of routing it to a serial device ([TCP] 4.4.1.2). -/
def ServerAduStep (s : Server) (req : Adu) (s' : Server) (rsp : Option Adu) : Prop :=
  s.WellFormed ∧ s'.WellFormed ∧
  if ¬ req.WellFormed ∨ req.protocolId ≠ 0 ∨
      (s.caps.isGateway = true ∧ req.unitId = 0xFF) then rsp = none ∧ s' = s
  else ∃ out, ServerStep s req.pdu s' out ∧ ResponseAdu req out rsp

/- Modbus text (verbatim):
[TCP] 4.4.2.2:
                                          Parse the
                                          MBAP header
[TCP] 4.4.2.2:
             MB Indication    [Error on MBAP ]            [MBAP OK]
             discarded
[TCP] 4.4.2.1:
                                          [MB Indication discarded]            [Reception of a MODBUS indication
                                                                               from TCP Mgt]
[TCP] 4.4.2.2, Figure 16:
                                          Parse the
                                          MBAP header

             MB Indication    [Error on MBAP ]            [MBAP OK]
             discarded

                                                                   Instantiate a
                                                                   MB Transaction

                                          [No Transaction available]             [Transaction available]

                                                                                     Parse The MB
                                                                                     PDU

                                                                       [Error on MB PDU]
                                                 MB Transaction
                                                 refused
                                                                                                 [OK]

                                                                                       MB Transaction
                                                                                       accepted

                      Figure 16: MODBUS PDU Checking activity diagram
-/
/-- The server on what `decodeFrame` finds at the head of its receive
stream. [TCP] figure 16 leads "Parse the MBAP header" by "[Error on MBAP ]"
to "MB Indication discarded": an MBAP Length outside 2-254 gets no response, no
transaction is instantiated, and the server is unchanged. A whole ADU goes
to `ServerAduStep`; an incomplete one waits for more bytes. -/
def ServerFrameStep (s : Server) (f : Frame) (s' : Server) (rsp : Option Adu) : Prop :=
  s.WellFormed ∧ s'.WellFormed ∧
  match f with
  | .error _ => rsp = none ∧ s' = s
  | .needMore => rsp = none ∧ s' = s
  | .adu a _ => ServerAduStep s a s' rsp


/- Modbus text (verbatim):
[TCP] 4.4.1.2:
             • The instantiation of a MODBUS transaction that enables the Client to memorize all
                 required information in order to bind later the response to the request and to send
                 the confirmation to the user application.
             • The encoding of the MODBUS request (PDU + MPAB header). The user application
                 that initiates the demand has to provide all required information which enables the
                 Client to encode the request. The MODBUS PDU is encoded according to the
                 MODBUS Application Protocol Specification [1]. (MB function code, associated
                 parameters and application data ). All fields of the MBAP header are filled. Then,
                 the MODBUS request ADU is built prefixing the PDU with the MBAP header
-/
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

/- Modbus text (verbatim):
[TCP] 4.4.1.2:
          The transaction identifier is used to associate the future response with the request.
          So, at a time, on a TCP connection, this identifier must be unique. There are
          several manners to use the transaction identifier:
               - For example, it can be used as a simple "TCP sequence number" with a
                  counter which is incremented at each request.
               - It can also be judiciously used as a smart index or pointer to identify a
                  transaction context in order to memorize the current remote server and the
                  pending MODBUS request.
[TCP] 4.4.1.2:
       Normally, on MODBUS serial line a client must send one request at a time. This means
       that the client must wait for the answer to the first request before sending a second
       request. On TCP/MODBUS, several requests can be sent without waiting for a
       confirmation to the same server. The MODBUS/TCP to MODBUS serial line gateway is
       in charge of ensuring compatibility between these two behaviors.
       The number of requests accepted by a server depends on its capacity in term of
       number of resources and size of the TCP windows. In the same way the number of
       transactions initialized simultaneously by a client depends also on its resource capacity.
       This implementation parameter is called "NumberMaxOfClientTransaction" and must
       be described as one of the MODBUS client features. Depending of the device type this
       parameter can take a value from 1 to 16.
-/
/-- The client's outstanding requests on one connection: "at a time, on a TCP
connection, this identifier must be unique"; the number outstanding is at
most "NumberMaxOfClientTransaction", which "can take a value from 1 to 16"
([TCP] 4.4.1.2, 4.2.1 rule 4). -/
def ClientPendingOk (pending : List Txn) (maxTransactions : Nat) : Prop :=
  (pending.map Txn.tid).Nodup ∧ 1 ≤ maxTransactions ∧ maxTransactions ≤ 16 ∧
  pending.length ≤ maxTransactions ∧
  ∀ t ∈ pending, t.tid < 65536 ∧ EncodesRequest t.req (encodeRequest t.req)

/- Modbus text (verbatim):
[TCP] 3.1.3:
     •     Length - The length field is a byte count of the following fields, including the Unit
           Identifier and data fields.
[TCP] 3.1.3:
   Protocol Identifier      2 Bytes     0 = MODBUS protocol       Initialized by the   Recopied by the
                                                                  client               server from the
                                                                                       received
                                                                                       request
[TCP] 4.4.1.2:
          The transaction identifier is used to associate the future response with the request.
          So, at a time, on a TCP connection, this identifier must be unique. There are
          several manners to use the transaction identifier:
               - For example, it can be used as a simple "TCP sequence number" with a
                  counter which is incremented at each request.
               - It can also be judiciously used as a smart index or pointer to identify a
                  transaction context in order to memorize the current remote server and the
                  pending MODBUS request.
-/
/-- What a client sends for `req` to `target`, with `pending` the
transactions outstanding on the connection: the bytes `encodeAdu a`, whose
Length is "a byte count of the following fields, including the Unit
Identifier and data fields", with Protocol Identifier "0 = MODBUS protocol"
(both initialized by the client, the MBAP table of [TCP] 3.1.3), a PDU that encodes `req`, a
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

/- Modbus text (verbatim):
[TCP] 4.4.1.3:
  4.4.1.3   Process MODBUS Confirmation
       When a response frame is received on a TCP connection, the Transaction Identifier
       carried in the MBAP header is used to associate the response with the original request
       previously sent on that TCP connection:
       • If the Transaction Identifier doesn't refer to any MODBUS pending transaction, the
            response must be discarded.
       • If the Transaction Identifier refers to a MODBUS pending transaction, the response
            must be parsed in order to send a MODBUS Confirmation to the User Application
            (positive or negative confirmation)
-/
inductive ClientReceive where
  /-- "If the Transaction Identifier doesn't refer to any MODBUS pending
  transaction, the response must be discarded." -/
  | discard
  /-- A response to the pending transaction `t`: "the response must be
  parsed in order to send a MODBUS Confirmation to the User Application
  (positive or negative confirmation)". -/
  | confirmation (t : Txn) (c : Confirmation)
  deriving DecidableEq, Repr

/- Modbus text (verbatim):
[TCP] 3.1.3:
        •    Unit Identifier – This field is used for intra-system routing purpose. It is typically
             used to communicate to a MODBUS+ or a MODBUS serial line slave through a
             gateway between an Ethernet TCP-IP network and a MODBUS serial line. This field is
             set by the MODBUS Client in the request and must be returned with the same value in
             the response by the server.
[TCP] 4.4.1.3:
       Parsing the response consists in verifying the MBAP Header and the MODBUS PDU
       response:
       • MBAP Header
           After the verification of the Protocol Identifier that must be 0x0000, the length gives
           the size of the MODBUS response.
           If the response comes from a MODBUS server device directly connected to the
           TCP/IP network, the TCP connection identification is sufficient to unambiguously
           identify the remote server. Therefore, the Unit Identifier carried in the MBAP
           header is not significant (value 0xFF) and must be discarded.
           If the remote server is connected on a Serial Line sub-network and the response
           comes from a bridge, a router or a gateway, then the Unit Identifier (value != 0xFF)
           identifies the remote MODBUS server which has originally sent the response.
-/
/-- The Unit Identifier of a response is the one a client expects
([TCP] 3.1.3: "This field is set by the MODBUS Client in the request and
must be returned with the same value in the response by the server";
[TCP] 4.4.1.3: "the Unit Identifier carried in the MBAP header is not
significant (value 0xFF) and must be discarded", and from a gateway "the
Unit Identifier (value != 0xFF) identifies the remote MODBUS server which
has originally sent the response"). -/
def UnitEchoed : UnitTarget → Byte → Bool
  | .direct, _ => true
  | .gateway slave, unit => unit.val == slave

/- Modbus text (verbatim):
[TCP] 4.4.1.3:
       Parsing the response consists in verifying the MBAP Header and the MODBUS PDU
       response:
       • MBAP Header
           After the verification of the Protocol Identifier that must be 0x0000, the length gives
           the size of the MODBUS response.
           If the response comes from a MODBUS server device directly connected to the
           TCP/IP network, the TCP connection identification is sufficient to unambiguously
           identify the remote server. Therefore, the Unit Identifier carried in the MBAP
           header is not significant (value 0xFF) and must be discarded.
           If the remote server is connected on a Serial Line sub-network and the response
           comes from a bridge, a router or a gateway, then the Unit Identifier (value != 0xFF)
           identifies the remote MODBUS server which has originally sent the response.
-/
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
        | .gateway _ =>
            if UnitEchoed t.target a.unitId = false then .confirmation t (.negative .badUnitId)
            else .confirmation t (confirm t.req a.pdu)

/- Modbus text (verbatim):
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
-/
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

/- Modbus text (verbatim):
[TCP] 4.4.1.1:
                     [Confirmation error]                           [Retries number not reached]        Send MODBUS request
                                                                                                        To TCP management
[TCP] 4.4.1.1:
                                            [Retries number reached]
  Send positive
  confirmation to                                                                     [Send Not OK]                        [Send OK]
  User Application
-/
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

/- Modbus text (verbatim):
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
-/
/-- The retained continuation belongs to this target and access code;
unrelated responses cannot authorize a continuation ([APP] 6.21). -/
def Client.deviceIdStream (c : Client) (operation : Nat) (target : UnitTarget)
    (req : Request) : Option DeviceIdStream :=
  match req with
  | .readDeviceIdentification code _ =>
      c.deviceIdStreams.find? fun p =>
        p.operation = operation && p.target = target && p.previous.code = code
  | _ => none

/- Modbus text (verbatim):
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
-/
/-- The preceding response of this logical stream supplies its next
object identifier ([APP] 6.21). -/
def Client.previousDeviceId (c : Client) (operation : Nat) (target : UnitTarget)
    (req : Request) : Option DevIdResponse :=
  (c.deviceIdStream operation target req).map DeviceIdStream.previous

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
-/
/-- An unknown requested object causes the server to restart at zero
([APP] 6.21); such a response starts a new accumulation. Otherwise the
objects continue the same operation's previous pages. -/
def Client.deviceIdReceived (c : Client) (t : Txn) (r : DevIdResponse) : List Nat :=
  let previous :=
    if r.objects.head?.map Prod.fst = some 0 then []
    else ((c.deviceIdStream t.operation t.target t.req).map DeviceIdStream.receivedIds).getD []
  previous ++ r.objects.map Prod.fst

/- Modbus text (verbatim):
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
  6.21    43 / 14 (0x2B / 0x0E) Read Device Identification
  This function code allows reading the identification and additional information relative to the
  physical and functional description of a remote device, only.
  The Read Device Identification interface is modeled as an address space composed of a set
  of addressable data elements. The data elements are called objects and an object Id identifies
  them.
  The interface consists of 3 categories of objects :
      ▪ Basic Device Identification. All objects of this category are mandatory : VendorName,
         Product code, and revision number.
      ▪ Regular Device Identification. In addition to Basic data objects, the device provides
         additional and optional identification and description data objects. All of the objects of
         this category are defined in the standard but their implementation is optional .
      ▪ Extended Device Identification. In addition to regular data objects, the device provides
         additional and optional identification and description private data about the physical
         device itself. All of these data are device dependent.
-/
/-- A page continues its identification stream, given `ids`, the object
ids of the stream so far with this page's ([APP] 6.21): "An object is
indivisible"; "For the following transactions, the client must set the
Object Id to the value returned by the server in its previous response";
"Basic Device Identification. All objects of this category are mandatory".
No object is returned twice, a continuation names an object not yet
returned, and a complete stream holds objects 0, 1 and 2. -/
def DevIdStreamOk (ids : List Nat) (r : DevIdResponse) : Bool :=
  decide (ids.Nodup ∧
    (if r.moreFollows then r.nextObjectId ∉ ids else [0, 1, 2].all (fun i => i ∈ ids)))

/- Modbus text (verbatim):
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
  6.21    43 / 14 (0x2B / 0x0E) Read Device Identification
  This function code allows reading the identification and additional information relative to the
  physical and functional description of a remote device, only.
  The Read Device Identification interface is modeled as an address space composed of a set
  of addressable data elements. The data elements are called objects and an object Id identifies
  them.
  The interface consists of 3 categories of objects :
      ▪ Basic Device Identification. All objects of this category are mandatory : VendorName,
         Product code, and revision number.
      ▪ Regular Device Identification. In addition to Basic data objects, the device provides
         additional and optional identification and description data objects. All of the objects of
         this category are defined in the standard but their implementation is optional .
      ▪ Extended Device Identification. In addition to regular data objects, the device provides
         additional and optional identification and description private data about the physical
         device itself. All of these data are device dependent.
-/
/-- Parse a response in its stream context as well as its transaction
context. A complete stream includes every mandatory basic object; its
continuation names an object not already returned ([APP] 6.21). -/
def Client.receive (c : Client) (a : Adu) : ClientReceive :=
  match clientReceive c.pending a with
  | .confirmation t (.positive (.normal (.readDeviceIdentification r))) =>
      let ids := c.deviceIdReceived t r
      if r.code ≠ .specific ∧ DevIdStreamOk ids r = false then
        .confirmation t (.negative .badDeviceIdStream)
      else .confirmation t (.positive (.normal (.readDeviceIdentification r)))
  | result => result

/- Modbus text (verbatim):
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
-/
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

/- Modbus text (verbatim):
[TCP] 4.4.1.2:
       Normally, on MODBUS serial line a client must send one request at a time. This means
       that the client must wait for the answer to the first request before sending a second
       request. On TCP/MODBUS, several requests can be sent without waiting for a
       confirmation to the same server. The MODBUS/TCP to MODBUS serial line gateway is
       in charge of ensuring compatibility between these two behaviors.
       The number of requests accepted by a server depends on its capacity in term of
       number of resources and size of the TCP windows. In the same way the number of
       transactions initialized simultaneously by a client depends also on its resource capacity.
       This implementation parameter is called "NumberMaxOfClientTransaction" and must
       be described as one of the MODBUS client features. Depending of the device type this
       parameter can take a value from 1 to 16.
-/
/-- Client state respects its transaction bounds and retains only one
incomplete stream per target and access code ([TCP] 4.4.1.2, [APP] 6.21). -/
def Client.WellFormed (c : Client) : Prop :=
  ClientPendingOk c.pending c.maxTransactions ∧
  (c.deviceIdStreams.map fun p => (p.operation, p.target, p.previous.code)).Nodup ∧
  ∀ p ∈ c.deviceIdStreams, p.previous.code ≠ .specific ∧ p.previous.moreFollows = true ∧
    p.receivedIds.Nodup ∧ 0 ∈ p.receivedIds ∧ p.previous.nextObjectId ∉ p.receivedIds

/- Modbus text (verbatim):
[TCP] 4.4.1.2:
       Normally, on MODBUS serial line a client must send one request at a time. This means
       that the client must wait for the answer to the first request before sending a second
       request. On TCP/MODBUS, several requests can be sent without waiting for a
       confirmation to the same server. The MODBUS/TCP to MODBUS serial line gateway is
       in charge of ensuring compatibility between these two behaviors.
       The number of requests accepted by a server depends on its capacity in term of
       number of resources and size of the TCP windows. In the same way the number of
       transactions initialized simultaneously by a client depends also on its resource capacity.
       This implementation parameter is called "NumberMaxOfClientTransaction" and must
       be described as one of the MODBUS client features. Depending of the device type this
       parameter can take a value from 1 to 16.
-/
/-- A new client has no transactions or fabricated stream history. Later
history is populated only by validated responses in `ClientStep`
([TCP] 4.4.1.2, [APP] 6.21). -/
def ClientInitial (c : Client) : Prop :=
  c.WellFormed ∧ c.pending = [] ∧ c.deviceIdStreams = [] ∧ c.connected = false

/- Modbus text (verbatim):
[TCP] 4.4.1.1:
             A MODBUS client can receive three events:
             • A new demand from the user application to send a request, in this case a MODBUS
                 request has to be encoded and be sent on the network using the TCP management
                 component service. The lower layer ( TCP management module) can give back an
                 error due to a TCP connection error, or some other errors.
             • A response from the TCP management, in this case the client has to analyze the
                 content of the response and send a confirmation to the user application
             • The expiration of a Time out due to a non-response. A new retry can be sent on the
                 network or a negative confirmation can be sent to the User Application.
                 Remark : These retries are initiated by the MODBUS client, some other retries can
                 also be done by the TCP layer in case of TCP acknowledge lack.
[TCP] 4.4.1.1:
             [Reveive_Response_from_TCP_Mgt]
                                                                                                            [Request_from_the_user application]
                                                                       Waiting_response_timer_expires
[TCP] 4.4.1.1:
                                            [Retries number reached]
  Send positive
  confirmation to                                                                     [Send Not OK]                        [Send OK]
  User Application
-/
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

/- Modbus text (verbatim):
[TCP] 4.4.1.2:
                                [No Transaction available]
[TCP] 4.4.2.2:
                                          [No Transaction available]             [Transaction available]
[TCP] 4.4.1.1:
                                            [Retries number reached]
  Send positive
  confirmation to                                                                     [Send Not OK]                        [Send OK]
  User Application
[TCP] 4.4.1.3:
       • MODBUS Response PDU
           The function code must be verified and the MODBUS response format analyzed
           according to the MODBUS Application Protocol:
            • if the function code is the same as the one used in the request, and if the
               response format is correct, then the MODBUS response is given to the user
               application as a Positive Confirmation.
            • If the function code is a MODBUS exception code (Function code + 80H), the
               MODBUS exception response is given to the user application as a Positive
               Confirmation.
            • If the function code is different from the one used in the request (=non
               expected function code), or if the format of the response is incorrect, then an
               error is signaled to the user application using a Negative Confirmation.
[TCP] 4.4.1.1, Figure 11:
                               Send negative
                               confirmation to user                                                                      Set Waiting
                               Application                                                                               response timer

                                            Figure 11: MODBUS Client Activity Diagram
[TCP] 4.4.1.2, Figure 12:
                                                             Instantiate a MB
                                                             transaction

                                [No Transaction available]

                                             [Transaction available]

                                                             Initialize the
                                                             transaction

                                                             Encode the MB
                                                             request PDU

                                                              Encode the
                                                              MBAP header

                                   Send a                    Send MB
                                   negative                  request to TCP
                                   confirmation to           Mgt
                                   the user
                                   application

                         Figure 12: Request building activity diagram
[TCP] 4.4.1.3, Figure 13:
                                      Send positive
                                      confirmation to user
                                      application

                                                Wait

                  Figure 13: Process MODBUS Confirmation activity diagram
-/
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

/- Modbus text (verbatim):
[TCP] 4.4.1.3:
  4.4.1.3   Process MODBUS Confirmation
       When a response frame is received on a TCP connection, the Transaction Identifier
       carried in the MBAP header is used to associate the response with the original request
       previously sent on that TCP connection:
       • If the Transaction Identifier doesn't refer to any MODBUS pending transaction, the
            response must be discarded.
       • If the Transaction Identifier refers to a MODBUS pending transaction, the response
            must be parsed in order to send a MODBUS Confirmation to the User Application
            (positive or negative confirmation)
-/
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

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (the pending transactions but one, list helper).
-/
/-- The transactions other than `t`. -/
def Client.without (c : Client) (t : Txn) : List Txn := c.pending.filter (fun u => u.tid ≠ t.tid)

/- Modbus text (verbatim):
[TCP] 4.4.1.3:
  4.4.1.3   Process MODBUS Confirmation
       When a response frame is received on a TCP connection, the Transaction Identifier
       carried in the MBAP header is used to associate the response with the original request
       previously sent on that TCP connection:
       • If the Transaction Identifier doesn't refer to any MODBUS pending transaction, the
            response must be discarded.
       • If the Transaction Identifier refers to a MODBUS pending transaction, the response
            must be parsed in order to send a MODBUS Confirmation to the User Application
            (positive or negative confirmation)
-/
/-- The transaction ends with a negative confirmation and is no longer
pending, so a later response with its Transaction Identifier is discarded
([TCP] 4.4.1.3). -/
def GiveUp (c : Client) (t : Txn) (why : NegativeReason) (c' : Client)
    (acts : List ClientAction) : Prop :=
  c'.pending = c.without t ∧ c'.connected = c.connected ∧
  acts = [.negative t.req (some t.tid) why]

/- Modbus text (verbatim):
[TCP] 4.4.1.1:
                     [Confirmation error]                           [Retries number not reached]        Send MODBUS request
                                                                                                        To TCP management
[TCP] 4.2.1.1:
    2) It is recommended to keep the TCP connection opened with a remote device and not
       to open and close it for each MODBUS/TCP transaction,
       Remark: However the MODBUS client must be capable of accepting a close request
       from the server and closing the connection. The connection can be reopened when
       required.
[TCP] 4.4.1.1, Figure 11:
                               Send negative
                               confirmation to user                                                                      Set Waiting
                               Application                                                                               response timer

                                            Figure 11: MODBUS Client Activity Diagram
-/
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

/- Modbus text (verbatim):
[TCP] 4.4.1.3:
       • MODBUS Response PDU
           The function code must be verified and the MODBUS response format analyzed
           according to the MODBUS Application Protocol:
            • if the function code is the same as the one used in the request, and if the
               response format is correct, then the MODBUS response is given to the user
               application as a Positive Confirmation.
            • If the function code is a MODBUS exception code (Function code + 80H), the
               MODBUS exception response is given to the user application as a Positive
               Confirmation.
            • If the function code is different from the one used in the request (=non
               expected function code), or if the format of the response is incorrect, then an
               error is signaled to the user application using a Negative Confirmation.
[TCP] 4.4.1.1:
             A MODBUS client can receive three events:
             • A new demand from the user application to send a request, in this case a MODBUS
                 request has to be encoded and be sent on the network using the TCP management
                 component service. The lower layer ( TCP management module) can give back an
                 error due to a TCP connection error, or some other errors.
             • A response from the TCP management, in this case the client has to analyze the
                 content of the response and send a confirmation to the user application
             • The expiration of a Time out due to a non-response. A new retry can be sent on the
                 network or a negative confirmation can be sent to the User Application.
                 Remark : These retries are initiated by the MODBUS client, some other retries can
                 also be done by the TCP layer in case of TCP acknowledge lack.
[TCP] 4.2.1.1:
    2) It is recommended to keep the TCP connection opened with a remote device and not
       to open and close it for each MODBUS/TCP transaction,
       Remark: However the MODBUS client must be capable of accepting a close request
       from the server and closing the connection. The connection can be reopened when
       required.
[TCP] 4.4.1.1, Figure 11:
                               Send negative
                               confirmation to user                                                                      Set Waiting
                               Application                                                                               response timer

                                            Figure 11: MODBUS Client Activity Diagram
[TCP] 4.4.1.2, Figure 12:
                                                             Instantiate a MB
                                                             transaction

                                [No Transaction available]

                                             [Transaction available]

                                                             Initialize the
                                                             transaction

                                                             Encode the MB
                                                             request PDU

                                                              Encode the
                                                              MBAP header

                                   Send a                    Send MB
                                   negative                  request to TCP
                                   confirmation to           Mgt
                                   the user
                                   application

                         Figure 12: Request building activity diagram
[TCP] 4.4.1.3, Figure 13:
                                      Send positive
                                      confirmation to user
                                      application

                                                Wait

                  Figure 13: Process MODBUS Confirmation activity diagram
-/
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

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (client or server on a connection, type).
-/
/-- The role an entity has on one TCP connection. -/
inductive FlowRole where
  | client
  | server
  deriving DecidableEq, Repr

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (request or response, type).
-/
inductive AduKind where
  | request
  | response
  deriving DecidableEq, Repr

/- Modbus text (verbatim):
[TCP] 4.2.1.1:
    5) In case of a bi-directional communication between two remote MODBUS entities (
       each of them is client and server), it is necessary to open separate connections for
       the client data flow and for the server data flow.
-/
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

/- Modbus text (verbatim):
[TCP] 4.2.1.1:
    5) In case of a bi-directional communication between two remote MODBUS entities (
       each of them is client and server), it is necessary to open separate connections for
       the client data flow and for the server data flow.
-/
/-- An entity's connections, each with its one role, and the ADUs it sends
(`true`) and receives (`false`) on them. -/
def SeparateFlows {Conn : Type} (roles : List (Conn × FlowRole))
    (traffic : List (Conn × Bool × AduKind)) : Prop :=
  (roles.map Prod.fst).Nodup ∧
  ∀ conn sent k, (conn, sent, k) ∈ traffic →
    ∃ r, (conn, r) ∈ roles ∧ FlowAllows r sent k

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (offsets of byte strings, helper of OneAduPerSegment).
-/
/-- Offsets at which the pieces of a list of byte strings start and end. -/
def boundaries (xs : List Bytes) : List Nat := xs.scanl (fun acc x => acc + x.length) 0

/- Modbus text (verbatim):
[TCP] 4.2.1.1:
    6) A TCP frame must transport only one MODBUS ADU. It is advised against sending
       multiple MODBUS requests or responses on the same TCP PDU
-/
/-- "A TCP frame must transport only one MODBUS ADU" ([TCP] 4.2.1 rule 6): the
segments a sender emits carry a sequence of whole ADUs, and every ADU
boundary is a segment boundary. -/
def OneAduPerSegment (segments : List Bytes) : Prop :=
  ∃ adus : List Adu, (∀ a ∈ adus, a.WellFormed) ∧
    segments.flatten = (adus.map encodeAdu).flatten ∧
    ∀ b ∈ boundaries (adus.map encodeAdu), b ∈ boundaries segments

/-! ## TCP connection and configuration obligations ([TCP] 4.1-4.3) -/

/- Modbus text (verbatim):
[TCP] 4.1:
        The listening TCP port 502 is reserved for MODBUS communications. It is
        mandatory to listen by default on that port. However, some markets or applications
        might require that another port is dedicated to MODBUS over TCP. For that reason, it
        is highly recommended that the clients and the servers give the possibility to the user
        to parameterize the MODBUS over TCP port number. It is important to note that
        even if another TCP server port is configured for MODBUS service in certain
        applications, TCP server port 502 must still be available in addition to any
        application specific ports.
-/
/-- Port 502 remains available even when an application selects another
port; it is the default listening port ([TCP] 4.1, 4.2.1.2). -/
def ListeningPortsOk (selectedPort : Nat) (ports : List Nat) : Prop :=
  selectedPort ∈ ports ∧ 502 ∈ ports ∧ ∀ p ∈ ports, 1 ≤ p ∧ p < 65536

/- Modbus text (verbatim):
[TCP] 4.1:
        The listening TCP port 502 is reserved for MODBUS communications. It is
        mandatory to listen by default on that port. However, some markets or applications
        might require that another port is dedicated to MODBUS over TCP. For that reason, it
        is highly recommended that the clients and the servers give the possibility to the user
        to parameterize the MODBUS over TCP port number. It is important to note that
        even if another TCP server port is configured for MODBUS service in certain
        applications, TCP server port 502 must still be available in addition to any
        application specific ports.
-/
/-- The default Modbus server port ([TCP] 3.1.3, 4.1). -/
def defaultServerPort : Nat := 502

/- Modbus text (verbatim):
[TCP] 4.2.1.2:
       The MODBUS messaging service must provide a listening socket on Port 502, which
       permits to accept new connection and to exchange data with other devices.
       When the messaging service needs to exchange data with a remote server, it must
       open a new client connection with a remote Port 502 in order to exchange data with this
       distant. The local port must be higher than 1024 and different for each client
       connection.
-/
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

/- Modbus text (verbatim):
[TCP] 4.2.1.2:
       The MODBUS messaging service must provide a listening socket on Port 502, which
       permits to accept new connection and to exchange data with other devices.
       When the messaging service needs to exchange data with a remote server, it must
       open a new client connection with a remote Port 502 in order to exchange data with this
       distant. The local port must be higher than 1024 and different for each client
       connection.
[TCP] 4.1:
        The listening TCP port 502 is reserved for MODBUS communications. It is
        mandatory to listen by default on that port. However, some markets or applications
        might require that another port is dedicated to MODBUS over TCP. For that reason, it
        is highly recommended that the clients and the servers give the possibility to the user
        to parameterize the MODBUS over TCP port number. It is important to note that
        even if another TCP server port is configured for MODBUS service in certain
        applications, TCP server port 502 must still be available in addition to any
        application specific ports.
-/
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

/- Modbus text (verbatim):
[TCP] 4.2.3:
            In critical context the application programmer needs to choose the Access Control
            mode in order to secure its network access. In such a case he needs to Authorize/forbid
            access for each remote @IP. The user needs to provide a list of IP addresses and to
            specify for each IP address if it’s authorized or not. By default, on security mode, the IP
            addresses not configured by the user are forbidden. Therefore with the access control
            mode a connection coming from an unknown IP address is closed.
-/
/-- In security mode an unconfigured peer is forbidden, as is an explicit
denial; disabling this optional mode permits connections ([TCP] 4.2.3).
The policy is fixed configuration, not a choice made for each request. -/
def ConnectionAuthorized (securityMode : Bool) (policy : UInt32 → Option Bool)
    (peer : UInt32) : Prop :=
  securityMode = false ∨ policy peer = some true

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (decidability instance of the definition above it).
-/
/-- Access control is a decision from the configured mode and peer entry
([TCP] 4.2.3). -/
instance (mode : Bool) (policy : UInt32 → Option Bool) (peer : UInt32) :
    Decidable (ConnectionAuthorized mode policy peer) := by
  unfold ConnectionAuthorized
  infer_instance

/- Modbus text (verbatim):
[TCP] 4.2.1.1:
       • The first pool ( priority connection pool) is made of connections that are never
           closed on a local initiative. A configuration must be provided to set this pool up. The
           principle to be implemented is to associate a specific IP address with each possible
           connection of this pool. The devices with such IP addresses are said to be
           “marked”. Any new connection that is requested by a marked device must be
           accepted, and will be taken from the priority connection pool. It is also necessary to
           configure the maximum number of Connections allowed for each remote device to
           avoid that the same device uses all the connections of the priority pool.
       • The second pool (non-priority connection pool) contains connections for non
           marked devices. The rule that takes over here is to close the oldest connection
           when a new connection request arrives from a non-marked device and when there
           is no more connection available in the pool.
[TCP] 4.2.3:
            In critical context the application programmer needs to choose the Access Control
            mode in order to secure its network access. In such a case he needs to Authorize/forbid
            access for each remote @IP. The user needs to provide a list of IP addresses and to
            specify for each IP address if it’s authorized or not. By default, on security mode, the IP
            addresses not configured by the user are forbidden. Therefore with the access control
            mode a connection coming from an unknown IP address is closed.
-/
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

/- Modbus text (verbatim):
[TCP] 4.2.1.1:
       • The first pool ( priority connection pool) is made of connections that are never
           closed on a local initiative. A configuration must be provided to set this pool up. The
           principle to be implemented is to associate a specific IP address with each possible
           connection of this pool. The devices with such IP addresses are said to be
           “marked”. Any new connection that is requested by a marked device must be
           accepted, and will be taken from the priority connection pool. It is also necessary to
           configure the maximum number of Connections allowed for each remote device to
           avoid that the same device uses all the connections of the priority pool.
       • The second pool (non-priority connection pool) contains connections for non
           marked devices. The rule that takes over here is to close the oldest connection
           when a new connection request arrives from a non-marked device and when there
           is no more connection available in the pool.
-/
/-- Reserved quotas fit in the priority pool, so another marked peer
cannot exhaust a peer's reservation ([TCP] 4.2.1.1). -/
def ConnectionPolicy.WellFormed (p : ConnectionPolicy) : Prop :=
  p.prioritySlots.length ≤ p.priorityCapacity ∧
  ∀ peer, (p.marked peer = true ↔ peer ∈ p.prioritySlots) ∧
    p.priorityPeerLimit peer = p.prioritySlots.count peer

/- Modbus text (verbatim):
[TCP] 4.2.1.1:
       • The first pool ( priority connection pool) is made of connections that are never
           closed on a local initiative. A configuration must be provided to set this pool up. The
           principle to be implemented is to associate a specific IP address with each possible
           connection of this pool. The devices with such IP addresses are said to be
           “marked”. Any new connection that is requested by a marked device must be
           accepted, and will be taken from the priority connection pool. It is also necessary to
           configure the maximum number of Connections allowed for each remote device to
           avoid that the same device uses all the connections of the priority pool.
       • The second pool (non-priority connection pool) contains connections for non
           marked devices. The rule that takes over here is to close the oldest connection
           when a new connection request arrives from a non-marked device and when there
           is no more connection available in the pool.
-/
/-- Count only server connections belonging to the selected pool
([TCP] 4.2.1.1). Client connections have separate resource limits. -/
def poolConnections (p : ConnectionPolicy) (priority : Bool)
    (cs : List TcpConnection) : List TcpConnection :=
  cs.filter fun c => c.role = .server && p.marked c.peer = priority

/- Modbus text (verbatim):
[TCP] 4.2.1.1:
       • The first pool ( priority connection pool) is made of connections that are never
           closed on a local initiative. A configuration must be provided to set this pool up. The
           principle to be implemented is to associate a specific IP address with each possible
           connection of this pool. The devices with such IP addresses are said to be
           “marked”. Any new connection that is requested by a marked device must be
           accepted, and will be taken from the priority connection pool. It is also necessary to
           configure the maximum number of Connections allowed for each remote device to
           avoid that the same device uses all the connections of the priority pool.
       • The second pool (non-priority connection pool) contains connections for non
           marked devices. The rule that takes over here is to close the oldest connection
           when a new connection request arrives from a non-marked device and when there
           is no more connection available in the pool.
-/
/-- Both pool limits and every configured marked-peer limit hold
([TCP] 4.2.1.1). -/
def PoolsOk (p : ConnectionPolicy) (cs : List TcpConnection) : Prop :=
  p.WellFormed ∧
  (cs.filter fun c => c.role = .client).length ≤ p.clientCapacity ∧
  (poolConnections p true cs).length ≤ p.priorityCapacity ∧
  (poolConnections p false cs).length ≤ p.ordinaryCapacity ∧
  ∀ peer, p.marked peer = true →
    ((poolConnections p true cs).filter fun c => c.peer = peer).length ≤ p.priorityPeerLimit peer

/- Modbus text (verbatim):
[TCP] 4.2.1.1:
       • The first pool ( priority connection pool) is made of connections that are never
           closed on a local initiative. A configuration must be provided to set this pool up. The
           principle to be implemented is to associate a specific IP address with each possible
           connection of this pool. The devices with such IP addresses are said to be
           “marked”. Any new connection that is requested by a marked device must be
           accepted, and will be taken from the priority connection pool. It is also necessary to
           configure the maximum number of Connections allowed for each remote device to
           avoid that the same device uses all the connections of the priority pool.
       • The second pool (non-priority connection pool) contains connections for non
           marked devices. The rule that takes over here is to close the oldest connection
           when a new connection request arrives from a non-marked device and when there
           is no more connection available in the pool.
[TCP] 4.2.1.1:
    2) It is recommended to keep the TCP connection opened with a remote device and not
       to open and close it for each MODBUS/TCP transaction,
       Remark: However the MODBUS client must be capable of accepting a close request
       from the server and closing the connection. The connection can be reopened when
       required.
-/
/-- Only an unmarked connection can be closed locally. Remote termination
must be accepted for either pool ([TCP] 4.2.1.1 and rule 2). -/
def ConnectionClose (p : ConnectionPolicy) (remoteInitiated : Bool)
    (cs : List TcpConnection) (victim : TcpConnection) (cs' : List TcpConnection) : Prop :=
  PoolsOk p cs ∧ PoolsOk p cs' ∧ (cs.map TcpConnection.id).Nodup ∧
  victim ∈ cs ∧ (remoteInitiated = true ∨ victim.role = .client ∨
    p.marked victim.peer = false) ∧
  cs' = cs.filter (fun c => c.id ≠ victim.id)

/- Modbus text (verbatim):
[TCP] 4.2.1.1:
       • The first pool ( priority connection pool) is made of connections that are never
           closed on a local initiative. A configuration must be provided to set this pool up. The
           principle to be implemented is to associate a specific IP address with each possible
           connection of this pool. The devices with such IP addresses are said to be
           “marked”. Any new connection that is requested by a marked device must be
           accepted, and will be taken from the priority connection pool. It is also necessary to
           configure the maximum number of Connections allowed for each remote device to
           avoid that the same device uses all the connections of the priority pool.
       • The second pool (non-priority connection pool) contains connections for non
           marked devices. The rule that takes over here is to close the oldest connection
           when a new connection request arrives from a non-marked device and when there
           is no more connection available in the pool.
[TCP] 4.2.3:
            In critical context the application programmer needs to choose the Access Control
            mode in order to secure its network access. In such a case he needs to Authorize/forbid
            access for each remote @IP. The user needs to provide a list of IP addresses and to
            specify for each IP address if it’s authorized or not. By default, on security mode, the IP
            addresses not configured by the user are forbidden. Therefore with the access control
            mode a connection coming from an unknown IP address is closed.
-/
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

/- Modbus text (verbatim):
[TCP] 4.2.1.1:
          The TCP connection management is totally transparent for the user application module.
          The connection management module may accept a sufficient number of client and
          server connections.
          Nevertheless a mechanism must be implemented in case of exceeding the number of
          authorized connection. In such a case we recommend to close the oldest unused
          connection.
          A connection with a remote partner is established at the first packet received from a
          remote client or from the local user application. This connection will be closed if a
          termination arrived from the network or decided locally on the device. On reception of a
          connection request, the access control option can be used to forbid device accessibility
          to unauthorized clients.
[TCP] 4.2.1.2:
       The MODBUS messaging service must provide a listening socket on Port 502, which
       permits to accept new connection and to exchange data with other devices.
       When the messaging service needs to exchange data with a remote server, it must
       open a new client connection with a remote Port 502 in order to exchange data with this
       distant. The local port must be higher than 1024 and different for each client
       connection.
-/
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

/- Modbus text (verbatim):
[TCP] 4.2.1.1:
          The TCP connection management is totally transparent for the user application module.
          The connection management module may accept a sufficient number of client and
          server connections.
          Nevertheless a mechanism must be implemented in case of exceeding the number of
          authorized connection. In such a case we recommend to close the oldest unused
          connection.
          A connection with a remote partner is established at the first packet received from a
          remote client or from the local user application. This connection will be closed if a
          termination arrived from the network or decided locally on the device. On reception of a
          connection request, the access control option can be used to forbid device accessibility
          to unauthorized clients.
-/
/-- The recommended oldest-unused client reclamation policy
([TCP] 4.2.1.1, figure 7); it is not a mandatory part of admission. -/
def OldestUnusedClient (cs : List TcpConnection) (victim : TcpConnection) : Prop :=
  victim ∈ cs ∧ victim.role = .client ∧ victim.unused = true ∧
  ∀ c ∈ cs, c.role = .client → c.unused = true → victim.openedAt ≤ c.openedAt

/- Modbus text (verbatim):
[TCP] 4.2.2.3:
        •  No packet is sent on the half-open connection:
           The TCP half-open connection is seen opened from the Server side as long as the
           Keep Alive timer is not over. After that an error is returned to the TCP Management
           layer that can reset the connection.
        • If the Client opens a new connection before the Keep Alive timer is over :
          Two cases have to be studied:
           • The connection opening has the same characteristics as the half-open
               connection on the server side (same source and destination Ports, same source
               and destination IP Addresses), therefore the connection opening will fail at the
               TCP stack level after the Time-Out on Connection Establishment (75s on most of
               Berkeley implementations). To avoid this long Time-Out during which it is not
               possible to communicate, it is advised to ensure that different source port
               numbers than the previous one are used for a connection opening after a reboot
               on the client side.
-/
/-- [TCP] 4.2.2.3: after a reboot of the client, "it is advised to ensure
that different source port numbers than the previous one are used for a
connection opening" (advice, so not part of `TcpConnectionsOk`).
`beforeReboot` holds the client source ports in use before the reboot. -/
def RebootSourcePortsFresh (beforeReboot : List Nat) (connections : List TcpConnection) : Prop :=
  ∀ c ∈ connections, c.role = .client → c.localPort ∉ beforeReboot

/- Modbus text (verbatim):
[TCP] 4.2.1.1:
    1) Without explicit user requirement, it is recommended to implement the automatic TCP
       connection management
-/
/-- [TCP] 4.2.1.1 rule 1: "Without explicit user requirement, it is
recommended to implement the automatic TCP connection management" (a
recommendation). -/
def AutomaticManagementByDefault (explicitRequired automatic : Bool) : Prop :=
  explicitRequired = false → automatic = true

/- Modbus text (verbatim):
[TCP] 4.2.1.1:
    3) It is recommended for a MODBUS Client to open a minimum of TCP connections with
       a remote MODBUS server (with the same IP address). One connection per application
       could be a good choice.
-/
/-- [TCP] 4.2.1.1 rule 3: "It is recommended for a MODBUS Client to open a
minimum of TCP connections with a remote MODBUS server (with the same IP
address). One connection per application could be a good choice" (a
recommendation). `applications peer` is the number of local applications
that communicate with `peer`. -/
def ClientConnectionsMinimal (applications : UInt32 → Nat)
    (connections : List TcpConnection) : Prop :=
  ∀ peer, (connections.filter fun c => c.role = .client && c.peer = peer).length ≤
    applications peer

/- Modbus text (verbatim):
[APP] 7:
                                 MODBUS Exception Codes
  Code   Name                                Meaning
  01     ILLEGAL FUNCTION                    The function code received in the query is not an
                                             allowable action for the server. This may be
                                             because the function code is only applicable to
                                             newer devices, and was not implemented in the
                                             unit selected. It could also indicate that the server
                                             is in the wrong state to process a request of this
                                             type, for example because it is unconfigure d and
                                             is being asked to return register values.
  02     ILLEGAL DATA ADDRESS                The data address received in the query is not an
                                             allowable     address    for   the    server.   More
                                             specifically, the combination of reference number
                                             and transfer length is invalid. For a controller with
                                             100 registers, the PDU addresses the first register
                                             as 0, and the last one as 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 4, then this request
                                             will successfully operate (address -wise at least)
                                             on registers 96, 97, 98, 99. If a request is
                                             submitted with a starting register address of 96
                                             and a quantity of registers of 5, then this request
                                             will fail with Exception Code 0x02 “Illegal Data
                                             Address” since it attempts to operate on registers
                                             96, 97, 98, 99 and 100, and there is no register
                                             with address 100.
  03     ILLEGAL DATA VALUE                  A value contained in the query data field is not an
                                             allowable value for server. This indicates a fault in
                                             the structure of the remainder of a complex
                                             request, such as that the implied length is
                                             incorrect. It specifically does NOT mean that a
                                             data item submitted for storage in a register has a
                                             value outside the expectation of the application
                                             program, since the MODBUS protocol is unaware
                                             of the significance of any particular value of any
                                             particular register.
  04     SERVER DEVICE FAILURE               An unrecoverable error occurred while the server
                                             was attempting to perform the requested action.
  05     ACKNOWLEDGE                         Specialized use in conjunction with programming
                                             commands.
                                             The server has accepted the request and is
                                             processing it, but a long duration of time will be
                                             required to do so. This response is returned to
                                             prevent a timeout error from occurring in the
                                             client. The client can next issue a Poll Program
                                             Complete message to determine if processing is
                                             completed.
  06     SERVER DEVICE BUSY                  Specialized use in conjunction with programming
                                             commands.
                                             The server is engaged in processing a long–
                                             duration program command. The client should
                                             retransmit the message later when the server is
                                             free.
  08     MEMORY PARITY ERROR                 Specialized use in conjunction with function codes
                                             20 and 21 and reference type 6, to indicate that
                                             the extended file area failed to pass a consistency
                                             check.
                                             The server attempted to read record file, but
                                             detected a parity error in the memory. The client
                                             can retry the request, but service may be required
-/
/-- [APP] 7, code 06: "The client should retransmit the message later when
the server is free" (a SHOULD). The exception reaches the user application
as a positive confirmation ([TCP] 4.4.1.3), so the retransmission is a new
demand of the same request to the same target among the client's later
events; it is not a step of `ClientStep`. -/
def RetransmitsAfterBusy (target : UnitTarget) (req : Request)
    (later : List ClientEvent) : Prop :=
  ∃ operation, ClientEvent.demand target req operation ∈ later

/- Modbus text (verbatim):
[TCP] 4.2.1.2:
          A MODBUS request has to be sent on the right TCP connection already opened. The IP
          address of the remote is used to find the TCP connection. In case of multiple TCP
          connections opened with the same remote, one connection has to be chosen to send
          the MODBUS message, different choice criteria can be used like the oldest one, the
          first one. The connection has to maintain open during all the MODBUS communications.
          As described in the following sections a client can initiate several MODBUS
          transactions with a server without waiting the ending of the previous one.
-/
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

/- Modbus text (verbatim):
[TCP] 4.3.3.1:
             network addresses, and the capability to control network traffic. The Subnet Mask
             has to be consistent with the IP address class of the local IP address.
-/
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

/- Modbus text (verbatim):
[TCP] 4.3.2:
          These parameters allow setting the high water mark for the Send and the Receive
          Socket. They can be adjusted for flow control management. The size of the received
          buffer is the maximum size advertised window for that connection. Socket buffer sizes
          must be increased in order to increase performances. Nevertheless these values must
          be smaller than internal driver resources in order to close the TCP window before
          exhausting internal driver resources.
-/
/-- Socket high-water marks stay below internal driver resources so the
TCP window closes before those resources are exhausted ([TCP] 4.3.2).
The standard gives no fixed sizes. -/
def SocketBuffersOk (receiveBuffer sendBuffer driverResources : Nat) : Prop :=
  0 < receiveBuffer ∧ 0 < sendBuffer ∧
  receiveBuffer < driverResources ∧ sendBuffer < driverResources

/- Modbus text (verbatim):
[TCP] 4.3.2:
        In order to have better real-time behavior it is recommended to send small amounts of
        data directly without trying to gather them in a single segment. That is why it is
        recommended to force the TCP-NODELAY option that disables the "NAGLE algorithm"
        on client and server connections.
[TCP] 4.3.2:
        It is recommended specifying the SO-REUSEADDR option for each client and server
        connection to bypass this restriction. This option allows the process to assign itself a
        port number that is part of a connection that is in the 2MSL wait for client and listening
        socket.
[TCP] 4.3.2:
        It is recommended to enable the KEEPALIVE option on both client and server
        connection in order to poll the other end to know if the distant has either crashed and is
        down or crashed and rebooted.
-/
/-- The socket options [TCP] 4.3.2 recommends for every client and server
connection: TCP-NODELAY forced, SO-REUSEADDR specified and KEEPALIVE
enabled (recommendations, as `AutomaticManagementByDefault`). -/
def SocketOptionsRecommended (noDelay reuseAddress keepalive : Bool) : Prop :=
  noDelay = true ∧ reuseAddress = true ∧ keepalive = true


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
/- Modbus text (verbatim):
  None: this definition states no rule of the documents (example state).
-/
private def exampleClientIdle : Client :=
  { maxTransactions := 1, maxRetries := 0, connected := true, pending := [], deviceIdStreams := [] }
/- Modbus text (verbatim):
  None: this definition states no rule of the documents (example state).
-/
private def exampleClientWaiting : Client :=
  { exampleClientIdle with pending := [⟨0x1501, .readHoldingRegisters 4 1, .direct, 0, 0⟩] }
/- Modbus text (verbatim):
  None: this definition states no rule of the documents (example ADU of [TCP] 4.4.1.2).
-/
private def exampleRequestAdu : Adu := ⟨0x1501, 0, 0xFF, [3, 0, 4, 0, 1]⟩
/- Modbus text (verbatim):
  None: this definition states no rule of the documents (example ADU).
-/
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
/- Modbus text (verbatim):
  None: this definition states no rule of the documents (example actions).
-/
private def exampleBadClientActions : List ClientAction :=
  [.positive 0x1501 (.normal (.readHoldingRegisters [43]))]

example : ¬ ClientStep exampleClientWaiting (.response exampleResponseAdu)
    exampleClientIdle exampleBadClientActions := by
  intro h
  have wrong := h.2.2.2.2.2.2.2
  exact (by decide : exampleBadClientActions ≠
    [.positive 0x1501 (.normal (.readHoldingRegisters [42]))]) wrong


end Modbus
