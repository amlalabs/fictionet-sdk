import Modbus.Spec.ProtoSpec

section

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

end Modbus

end
