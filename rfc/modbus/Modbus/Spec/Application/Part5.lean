import Modbus.Spec.Application.Part4

section

namespace Modbus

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

end Modbus

end
