import Modbus.Spec.Application.Part2

section

namespace Modbus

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

end Modbus

end
