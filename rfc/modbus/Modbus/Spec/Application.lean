import Modbus.Spec.Application.Part5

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

end Modbus

end
