import Modbus.Spec.Application.Part3

section

namespace Modbus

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

end Modbus

end
