import SshConnection.Part2

namespace Ssh

/- RFC text (verbatim):
RFC 4252 5.1:
     The client MAY send several authentication requests without waiting
     for responses from previous requests.  The server MUST process each
     request completely and acknowledge any failed requests with a
     SSH_MSG_USERAUTH_FAILURE message before processing the next request.

RFC 4252 5.1:
     A request that requires further messages to be exchanged will be
     aborted by a subsequent request.  A client MUST NOT send a subsequent
     request if it has not received a response from the server for a
     previous request.  A SSH_MSG_USERAUTH_FAILURE message MUST NOT be
     sent for an aborted method.

RFC 4252 5:
     An authentication request MAY result in a further exchange of
     messages.  All such messages depend on the authentication 'method
     name' used, and the client MAY at any time continue with a new
     SSH_MSG_USERAUTH_REQUEST message, in which case the server MUST
     abandon the previous authentication attempt and continue with the new
     one.
-/
/-- The server's authentication sequence with outcomes `outs` for its first
requests (RFC 4252 §5, §5.1):
* the final replies in the trace are exactly the outcomes' replies, in
  request order: one per request, no FAILURE for an aborted method;
* "The server MUST process each request completely and acknowledge any failed
  requests with a SSH_MSG_USERAUTH_FAILURE message before processing the next
  request": a request's reply comes after it and before the next request is
  processed;
* a request is aborted only if it "requires further messages to be
  exchanged" (a method outside this spec that the server implements, which
  has sent method-specific messages) and a later request arrives, in which
  case "the server MUST abandon the previous authentication attempt and
  continue with the new one";
* a disconnect is the last outcome and the server sends nothing after it but
  a DISCONNECT;
* each step follows `ServerAuthStep` from the start state. -/
def ServerAuthTraceWith (Pr : Prims) (P : AuthPolicy) (sid : Bytes) (t : Trace)
    (outs : List AuthOutcome) : Prop :=
  let reqs := authRequestsRecv t
  outs.length ≤ reqs.length ∧
  outs.filterMap AuthOutcome.replyAt = authFinalsSent t ∧
  (∀ (k : Nat) p m, outs[k]? = some (.reply p m) →
    ∃ q u s a, reqs[k]? = some (q, u, s, a) ∧ q < p ∧
      ∀ q' u' s' a', reqs[k + 1]? = some (q', u', s', a') → p < q') ∧
  (∀ (k : Nat), outs[k]? = some .aborted →
    ∃ q u s n f q' u' s' a', reqs[k]? = some (q, u, s, .other n f) ∧ P.supportsOther n = true ∧
      reqs[k + 1]? = some (q', u', s', a') ∧
      ∃ j, q < j ∧ j < q' ∧ isMethodSpecificSendAt t j = true) ∧
  (∀ (k : Nat), outs[k]? = some .disconnected →
    k + 1 = outs.length ∧ ∃ q u s a, reqs[k]? = some (q, u, s, a) ∧
      (∃ j, q < j ∧ isClosingAt t j = true) ∧
      ∀ j, q < j → j < t.length → isClosingAt t j = true) ∧
  AuthStepsOk Pr P sid AuthState.start (reqs.map (fun (_, u, s, a) => (u, s, a))) outs

/- RFC text (verbatim):
RFC 4252 5.1:
     The client MAY send several authentication requests without waiting
     for responses from previous requests.  The server MUST process each
     request completely and acknowledge any failed requests with a
     SSH_MSG_USERAUTH_FAILURE message before processing the next request.
-/
def ServerAuthTraceOk (Pr : Prims) (P : AuthPolicy) (sid : Bytes) (t : Trace) : Prop :=
  ∃ outs, ServerAuthTraceWith Pr P sid t outs

/- States no RFC rule: message test. -/
/-- A server authentication message (51, 52, or method-specific 60-79). -/
def isAuthResponse (m : Msg) : Bool :=
  msgNum m = 51 || msgNum m = 52 || (60 ≤ msgNum m && msgNum m ≤ 79)

/- States no RFC rule: trace accessor. -/
def authRequestSendPositions (t : Trace) : List Nat :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .send (.userauthRequest ..) => some i
    | _ => none)

/- RFC text (verbatim):
RFC 4252 5.1:
     The client MAY send several authentication requests without waiting
     for responses from previous requests.  The server MUST process each
     request completely and acknowledge any failed requests with a
     SSH_MSG_USERAUTH_FAILURE message before processing the next request.
-/
/-- RFC 4252 §5.1: "The client MAY send several authentication requests
without waiting for responses from previous requests." ... "A request that
requires further messages to be exchanged will be aborted by a subsequent
request. A client MUST NOT send a subsequent request if it has not received a
response from the server for a previous request." (see the header). The
requests of the methods in this spec need no further messages (each is
answered by one FAILURE, SUCCESS, PK_OK or PASSWD_CHANGEREQ), so a client may
pipeline them. For a method outside this spec that exchanges further
messages (`multiStep`: the client knows which of its methods do), the client
has received an authentication message from the server before its next
request. -/
def ClientAuthTraceOk (multiStep : Bytes → Bool) (t : Trace) : Prop :=
  ∀ (k : Nat) i j, (authRequestSendPositions t)[k]? = some i →
    (authRequestSendPositions t)[k + 1]? = some j →
    (∃ u s n f, t[i]? = some (Ev.send (.userauthRequest u s (.other n f))) ∧ multiStep n = true) →
    ∃ p s m h, i < p ∧ p < j ∧ t[p]? = some (Ev.recv s m h) ∧ isAuthResponse m = true

/- RFC text (verbatim):
RFC 4252 7:
     The value of 'signature' is a signature by the corresponding private
     key over the following data, in the following order:

        string    session identifier
        byte      SSH_MSG_USERAUTH_REQUEST
        string    user name
        string    service name
        string    "publickey"
        boolean   TRUE
        string    public key algorithm name
        string    public key to be used for authentication

RFC 4252 9:
     The value of 'signature' is a signature with the private host key of
     the following data, in this order:

        string    session identifier
        byte      SSH_MSG_USERAUTH_REQUEST
        string    user name
        string    service name
        string    "hostbased"
        string    public key algorithm for host key
        string    public host key and certificates for client host
        string    client host name expressed as the FQDN in US-ASCII
        string    user name on the client host in ISO-10646 UTF-8 encoding
                   [RFC3629]
-/
/-- RFC 4252 §7: "The value of 'signature' is a signature by the corresponding
private key over the following data" (`publickeySignedData`, with this
connection's session identifier `sid`); RFC 4252 §9: "The value of 'signature' is a
signature with the private host key of the following data"
(`hostbasedSignedData`). Every signed request a client sends carries a
signature that verifies, under the key it names, over exactly that data,
whichever group equation of RFC 8032 the verifier checks (`AuthSigSendOk`). -/
def ClientAuthSigOk (Pr : Prims) (sid : Bytes) (t : Trace) : Prop :=
  ∀ m ∈ sentMsgs t, match m with
    | .userauthRequest u s (.publickeySigned alg key sig) =>
      AuthSigSendOk Pr alg key sig (publickeySignedData sid u s alg key) ∧
      SignatureSendValid alg key sig
    | .userauthRequest u s (.hostbased alg key host cuser sig) =>
      AuthSigSendOk Pr alg key sig (hostbasedSignedData sid u s alg key host cuser) ∧
      SignatureSendValid alg key sig
    | _ => True

/- RFC text (verbatim):
RFC 4252 5.1:
     Any non-authentication messages sent by the client after the request
     that resulted in SSH_MSG_USERAUTH_SUCCESS being sent MUST be passed
     to the service being run on top of this protocol.  Such messages can
     be identified by their message numbers (see Section 6).
-/
/-- The position of the request that resulted in SUCCESS: the last request
the server processed before it sent SUCCESS (it processes each request
completely before the next). -/
def successRequestPos (t : Trace) : Option Nat :=
  match (authFinalsSent t).find? (fun (_, m) => m == .userauthSuccess) with
  | some (p, _) => ((authRequestsRecv t).filter (fun r => r.1 < p)).getLast?.map (·.1)
  | none => none

/- RFC text (verbatim):
RFC 4252 5.1:
     Any non-authentication messages sent by the client after the request
     that resulted in SSH_MSG_USERAUTH_SUCCESS being sent MUST be passed
     to the service being run on top of this protocol.  Such messages can
     be identified by their message numbers (see Section 6).
-/
/-- Position `i` is before the request that resulted in SUCCESS was
processed (or no SUCCESS has been sent). -/
def beforeSuccessAt (t : Trace) (i : Nat) : Prop :=
  Msg.serviceAccept serviceConnection ∉ sentMsgs (t.take i) ∧
  match successRequestPos t with
  | some q => ¬ q < i
  | none => True

/- RFC text (verbatim):
RFC 4252 6:
     Message numbers of 80 and higher are reserved for protocols running
     after this authentication protocol, so receiving one of them before
     authentication is complete is an error, to which the server MUST
     respond by disconnecting, preferably with a proper disconnect message
     sent to ease troubleshooting.

RFC 4252 5.1:
     Any non-authentication messages sent by the client after the request
     that resulted in SSH_MSG_USERAUTH_SUCCESS being sent MUST be passed
     to the service being run on top of this protocol.  Such messages can
     be identified by their message numbers (see Section 6).
-/
/-- RFC 4252 §6: "Message numbers of 80 and higher are reserved for protocols
running after this authentication protocol, so receiving one of them before
authentication is complete is an error, to which the server MUST respond by
disconnecting". RFC 4252 §5.1: "Any non-authentication messages sent by the client
after the request that resulted in SSH_MSG_USERAUTH_SUCCESS being sent MUST
be passed to the service being run on top of this protocol. Such messages
can be identified by their message numbers". A message the service does not
recognize is answered with UNIMPLEMENTED (RFC 4253 §11.4). -/
def ServerAuthGateOk (t : Trace) (discarded : Nat → Bool := fun _ => false) : Prop :=
  ∀ (i : Nat) s m h, t[i]? = some (Ev.recv s m h) → discarded i = false → 80 ≤ msgNum m →
    let afterSuccess := (sentMsgs (t.take i)).contains (.serviceAccept serviceConnection) ||
      (match successRequestPos t with | some q => q < i | none => false)
    if afterSuccess then
      True
    else
      h = Handling.refused .beforeAuth ∧
      ∀ j, i < j → j < t.length → (∃ m', t[j]? = some (Ev.send m')) → isDisconnectSendAt t j = true

/- RFC text (verbatim):
RFC 4252 5.4:
     The SSH server may send an SSH_MSG_USERAUTH_BANNER message at any
     time after this authentication protocol starts and before
     authentication is successful.  This message contains text to be
     displayed to the client user before authentication is attempted.  The
     format is as follows:

        byte      SSH_MSG_USERAUTH_BANNER
        string    message in ISO-10646 UTF-8 encoding [RFC3629]
        string    language tag [RFC3066]
-/
/-- RFC 4252 §5.4: "The SSH server may send an SSH_MSG_USERAUTH_BANNER message
at any time after this authentication protocol starts and before
authentication is successful." The protocol starts when the server accepts
the "ssh-userauth" service (RFC 4253 §10). -/
def BannerTraceOk (t : Trace) : Prop :=
  ∀ (j : Nat) ms l, t[j]? = some (Ev.send (.userauthBanner ms l)) →
    (∃ i : Nat, i < j ∧ t[i]? = some (Ev.send (.serviceAccept serviceUserauth))) ∧
    ∀ i : Nat, t[i]? = some (Ev.send .userauthSuccess) → j < i

/-! ## RFC 4253 §10 service requests over the server's trace -/

/- States no RFC rule: message list accessor. -/
def serviceRequestsOf (ms : List Msg) : List Bytes :=
  ms.filterMap (fun m => match m with | .serviceRequest n => some n | _ => none)

/- States no RFC rule: message list accessor. -/
def serviceAcceptsOf (ms : List Msg) : List Bytes :=
  ms.filterMap (fun m => match m with | .serviceAccept n => some n | _ => none)

/- States no RFC rule: trace accessor. -/
/-- The SERVICE_REQUESTs the server processed, with their positions. -/
def serviceRequestsRecv (t : Trace) : List (Nat × Bytes) :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .recv _ (.serviceRequest n) .processed => some (i, n)
    | _ => none)

/- RFC text (verbatim):
RFC 4253 10:
     If the server rejects the service request, it SHOULD send an
     appropriate SSH_MSG_DISCONNECT message and MUST disconnect.

RFC 4253 10:
     If the server supports the service (and permits the client to use
     it), it MUST respond with the following:

        byte      SSH_MSG_SERVICE_ACCEPT
        string    service name
-/
/-- RFC 4253 §10: "If the server rejects the service request, it SHOULD send
an appropriate SSH_MSG_DISCONNECT message and MUST disconnect. ... If the
server supports the service (and permits the client to use it), it MUST
respond with" SERVICE_ACCEPT carrying the same service name. `supported` is
"supports the service (and permits the client to use it)", given the names
of the requests processed earlier on the connection: the RFC leaves the
permission to the server, which may for example permit one service request
per connection. The k-th
SERVICE_ACCEPT the server sends answers the k-th request it processed, comes
after it, and names that same, supported service; after a request it
rejects, the server sends nothing but DISCONNECT. That the reply (or the
disconnect) is sent at all is an obligation (`serviceObligation`). -/
def ServiceTraceOk (supported : List Bytes → Bytes → Bool) (t : Trace) : Prop :=
  let earlier := fun (k : Nat) => ((serviceRequestsRecv t).take k).map Prod.snd
  (∀ (j : Nat) «name», t[j]? = some (Ev.send (.serviceAccept «name»)) →
    ∃ i, (serviceRequestsRecv t)[(serviceAcceptsOf (sentMsgs (t.take j))).length]? = some (i, «name») ∧
      i < j ∧ supported (earlier (serviceAcceptsOf (sentMsgs (t.take j))).length) «name» = true) ∧
  (∀ k i «name», (serviceRequestsRecv t)[k]? = some (i, «name») →
    supported (earlier k) «name» = false →
    ∀ (j : Nat) m, i < j → t[j]? = some (Ev.send m) → isDisconnectMsg m = true)

/- RFC text (verbatim):
RFC 4253 10:
     After the key exchange, the client requests a service.  The service
     is identified by a name.  The format of names and procedures for
     defining new names are defined in [SSH-ARCH] and [SSH-NUMBERS].

RFC 4252 5.3:
     Authentication is complete when the server has responded with
     SSH_MSG_USERAUTH_SUCCESS.  All authentication related messages
     received after sending this message SHOULD be silently ignored.

RFC 4252 5.1:
     Any non-authentication messages sent by the client after the request
     that resulted in SSH_MSG_USERAUTH_SUCCESS being sent MUST be passed
     to the service being run on top of this protocol.  Such messages can
     be identified by their message numbers (see Section 6).
-/
/-- RFC 4253 §10 and RFC 4252 §5.3: application messages belong to the
service requested on this connection. The client may pipeline after its
request with explicit server authentication (§7); connection messages may
follow the authentication request that will succeed (§5.1), without waiting
to receive SUCCESS. The server starts the selected service only on acceptance. -/
def ServiceUseTraceOk (side : Side) (t : Trace) : Prop :=
  ∀ i m, t[i]? = some (Ev.send m) →
    let pre := t.take i
    (50 ≤ msgNum m ∧ msgNum m ≤ 79 →
      if side = .client then Msg.serviceRequest serviceUserauth ∈ sentMsgs pre
      else Msg.serviceAccept serviceUserauth ∈ sentMsgs pre) ∧
    (80 ≤ msgNum m ∧ msgNum m ≤ 127 →
      if side = .client then
        Msg.serviceRequest serviceConnection ∈ sentMsgs pre ∨
        ∃ u a, Msg.userauthRequest u serviceConnection a ∈ sentMsgs pre
      else
        Msg.serviceAccept serviceConnection ∈ sentMsgs pre ∨
        ∃ p s u a h, successRequestPos pre = some p ∧
          pre[p]? = some (Ev.recv s (.userauthRequest u serviceConnection a) h))

/-! ## RFC 4254 connection protocol rules -/

/- RFC text (verbatim):
RFC 4254 4:
     The recipient will respond to this message with
     SSH_MSG_REQUEST_SUCCESS or SSH_MSG_REQUEST_FAILURE if 'want reply' is
     TRUE.
-/
/-- RFC 4254 §4: "The recipient will respond to this message with
SSH_MSG_REQUEST_SUCCESS or SSH_MSG_REQUEST_FAILURE if 'want reply' is TRUE";
"If the recipient does not recognize or support the request, it simply
responds with SSH_MSG_REQUEST_FAILURE"; "replies to SSH_MSG_GLOBAL_REQUESTS
MUST be sent in the same order as the corresponding request messages". The
k-th reply sent answers the k-th processed request with want reply TRUE. -/
def wantReplyGlobals (received : List Msg) : List GlobalReq :=
  received.filterMap (fun m => match m with
    | .globalRequest true r => some r
    | _ => none)

/- RFC text (verbatim):
RFC 4254 4:
     The recipient will respond to this message with
     SSH_MSG_REQUEST_SUCCESS or SSH_MSG_REQUEST_FAILURE if 'want reply' is
     TRUE.
-/
def globalReplies (sent : List Msg) : List Msg :=
  sent.filter (fun m => match m with | .requestSuccess _ | .requestFailure => true | _ => false)

/- RFC text (verbatim):
RFC 4254 7.1:
     If a client passes 0 as port number to bind and has 'want reply' as
     TRUE, then the server allocates the next available unprivileged port
     number and replies with the following message; otherwise, there is no
     response-specific data.
-/
/-- The reply's content: tcpip-forward with port 0 is answered on success with
"uint32 port that was bound on the server", where "the server allocates the
next available unprivileged port number" (1024-65535, see the header);
otherwise "there is no response-specific data" for the two forwarding
requests. -/
def GlobalReplyContentOk (supported : GlobalReq → Bool) (r : GlobalReq) : Msg → Prop
  | .requestFailure => True
  | .requestSuccess d =>
    supported r ∧
    match r with
    | .tcpipForward _ 0 => ∃ p : UInt32, d = encU32 p ∧ 1024 ≤ p.toNat ∧ p.toNat ≤ 65535
    | .tcpipForward _ _ => d = []
    | .cancelTcpipForward _ _ => d = []
    | .other _ _ => True
  | _ => False

/- RFC text (verbatim):
RFC 4254 4:
     In general, the reply messages do not include request type
     identifiers.  To make it possible for the originator of a request to
     identify to which request each reply refers, it is REQUIRED that
     replies to SSH_MSG_GLOBAL_REQUESTS MUST be sent in the same order as
     the corresponding request messages.  For channel requests, replies
     that relate to the same channel MUST also be replied to in the right
     order.  However, channel requests for distinct channels MAY be
     replied to out-of-order.

RFC 4254 4:
     If the recipient does not recognize or support the request, it simply
     responds with SSH_MSG_REQUEST_FAILURE.
-/
def GlobalRepliesOk (supported : GlobalReq → Bool) (received sent : List Msg) : Prop :=
  (globalReplies sent).length ≤ (wantReplyGlobals received).length ∧
  ∀ (i : Nat) r m, (wantReplyGlobals received)[i]? = some r → (globalReplies sent)[i]? = some m →
    GlobalReplyContentOk supported r m

/- RFC text (verbatim):
RFC 4254 4:
     In general, the reply messages do not include request type
     identifiers.  To make it possible for the originator of a request to
     identify to which request each reply refers, it is REQUIRED that
     replies to SSH_MSG_GLOBAL_REQUESTS MUST be sent in the same order as
     the corresponding request messages.  For channel requests, replies
     that relate to the same channel MUST also be replied to in the right
     order.  However, channel requests for distinct channels MAY be
     replied to out-of-order.
-/
/-- Over a party's trace: at every point the replies sent so far follow
`GlobalRepliesOk` for the requests processed so far, so a reply never
precedes its request. That each is sent is `globalObligation`. -/
def GlobalRepliesTraceOk (supported : GlobalReq → Bool) (t : Trace) : Prop :=
  ∀ n, n ≤ t.length → GlobalRepliesOk supported (processedMsgs (t.take n)) (sentMsgs (t.take n))

/- States no RFC rule: message test. -/
def isOpenReply : Msg → Bool
  | .channelOpenConfirmation .. => true
  | .channelOpenFailure .. => true
  | _ => false

/- States no RFC rule: message test. -/
def isDataMsg : Msg → Bool
  | .channelData .. => true
  | .channelExtendedData .. => true
  | _ => false

/- RFC text (verbatim):
RFC 4254 5.2:
     Data sent with these messages consumes the same window as ordinary
     data.
-/
/-- Bytes of channel data a message carries (§5.2: extended data "consumes
the same window as ordinary data"). -/
def dataLen : Msg → Nat
  | .channelData _ d => d.length
  | .channelExtendedData _ _ d => d.length
  | _ => 0

/- RFC text (verbatim):
RFC 4254 6.3.2:
     Implementations MUST reject any X11 channel open requests if they
     have not requested X11 forwarding.

RFC 4254 7.2:
     Implementations MUST reject these messages unless they have
     previously requested a remote TCP/IP port forwarding with the given
     port number.
-/
/-- What this party's trace says about forwarding it asked for (RFC 4254
§6.3.2, §7.2): whether it sent an x11-req, and the ports of the tcpip-forward
requests it sent (a nonzero port, or for port 0 the port bound in the
server's success reply, §7.1). -/
structure ForwardState where
  x11Requested : Bool
  forwardedPorts : List UInt32

/- RFC text (verbatim):
RFC 4254 7.1:
     If a client passes 0 as port number to bind and has 'want reply' as
     TRUE, then the server allocates the next available unprivileged port
     number and replies with the following message; otherwise, there is no
     response-specific data.
-/
def boundPorts (t : Trace) : List UInt32 :=
  ((wantReplyGlobals (sentMsgs t)).zip (globalReplies (processedMsgs t))).filterMap (fun (r, m) =>
    match r, m with
    | .tcpipForward _ 0, .requestSuccess d => if d.length = 4 then some (UInt32.ofNat (beVal d)) else none
    | _, _ => none)

/- RFC text (verbatim):
RFC 4254 6.3.2:
     Implementations MUST reject any X11 channel open requests if they
     have not requested X11 forwarding.

RFC 4254 7.2:
     Implementations MUST reject these messages unless they have
     previously requested a remote TCP/IP port forwarding with the given
     port number.
-/
def forwardStateOf (t : Trace) : ForwardState where
  x11Requested := (sentMsgs t).any (fun m => match m with
    | .channelRequest _ _ (.x11Req ..) => true
    | _ => false)
  forwardedPorts := (sentMsgs t).filterMap (fun m => match m with
      | .globalRequest _ (.tcpipForward _ p) => if p = 0 then none else some p
      | _ => none) ++ boundPorts t

/- RFC text (verbatim):
RFC 4254 5.1:
     The remote side then decides whether it can open the channel, and
     responds with either SSH_MSG_CHANNEL_OPEN_CONFIRMATION or
     SSH_MSG_CHANNEL_OPEN_FAILURE.

RFC 4254 5.1:
     The 'recipient channel' is the channel number given in the original
     open request, and 'sender channel' is the channel number allocated by
     the other side.

RFC 4254 5.1:
     If the recipient of the SSH_MSG_CHANNEL_OPEN message does not support
     the specified 'channel type', it simply responds with
     SSH_MSG_CHANNEL_OPEN_FAILURE.  The client MAY show the 'description'
     string to the user.  If this is done, the client software should take
     the precautions discussed in [SSH-ARCH].

RFC 4254 5.1:
     Requests for assignments of new SSH_MSG_CHANNEL_OPEN 'reason code'
     values (and associated 'description' text) in the range of 0x00000005
     to 0xFDFFFFFF MUST be done through the IETF CONSENSUS method, as
     described in [RFC2434].  The IANA will not assign Channel Connection
     Failure 'reason code' values in the range of 0xFE000000 to
     0xFFFFFFFF.  Channel Connection Failure 'reason code' values in that
     range are left for PRIVATE USE, as described in [RFC2434].

RFC 4254 5.1:
     o  The range of 0xFE000000 to 0xFEFFFFFF is to be used in conjunction
        with locally assigned channels.  For example, if a channel is
        proposed with a 'channel type' of "example_session@example.com",
        but fails, then the response will contain either a 'reason code'
        assigned by the IANA (as listed above and in the range of
        0x00000001 to 0xFDFFFFFF) or a locally assigned value in the range
        of 0xFE000000 to 0xFEFFFFFF.  Naturally, if the server does not
        understand the proposed 'channel type', even if it is a locally
        defined 'channel type', then the 'reason code' MUST be 0x00000003,
        as described above, if the 'reason code' is sent.  If the server
        does understand the 'channel type', but the channel still fails to
        open, then the server SHOULD respond with a locally assigned
        'reason code' value consistent with the proposed, local 'channel
        type'.  It is assumed that practitioners will first attempt to use
        the IANA assigned 'reason code' values and then document their
        locally assigned 'reason code' values.

     o  There are no restrictions or suggestions for the range starting
        with 0xFF.  No interoperability is expected for anything used in
        this range.  Essentially, it is for experimentation.

RFC 4254 6.3.2:
     Implementations MUST reject any X11 channel open requests if they
     have not requested X11 forwarding.

RFC 4254 7.2:
     Implementations MUST reject these messages unless they have
     previously requested a remote TCP/IP port forwarding with the given
     port number.
-/
/-- RFC 4254 §5.1, §6.3.2, §7.2 rules on the reply to a CHANNEL_OPEN with
sender channel `sender`:
* "The remote side then decides whether it can open the channel, and responds
  with either SSH_MSG_CHANNEL_OPEN_CONFIRMATION or
  SSH_MSG_CHANNEL_OPEN_FAILURE";
* the confirmation's 'recipient channel' "is the channel number given in the
  original open request", and so is the failure's;
* standard channel types define no type-specific confirmation data;
* "Implementations MUST reject any X11 channel open requests if they have
  not requested X11 forwarding";
* forwarded-tcpip: "Implementations MUST reject these messages unless they
  have previously requested a remote TCP/IP port forwarding with the given
  port number";
* a channel type the recipient does not understand: "the 'reason code' MUST
  be 0x00000003". -/
def OpenReplyOk (known : Bytes → Bool) (fs : ForwardState) (sender : UInt32) (t : ChanType) : Msg → Prop
  | .channelOpenConfirmation r _ _ _ d =>
    r = sender ∧ (match t with | .other _ _ => True | _ => d = []) ∧
    known (chanTypeName t) = true ∧
    (match t with
     | .x11 .. => fs.x11Requested = true
     | .forwardedTcpip _ p _ _ => p ∈ fs.forwardedPorts
     | _ => True)
  | .channelOpenFailure r c _ _ =>
    r = sender ∧
    (0xFE000000 ≤ c ∧ c < 0xFF000000 → (chanTypeName t).contains 64 = true) ∧
    (known (chanTypeName t) = false → c = SSH_OPEN_UNKNOWN_CHANNEL_TYPE)
  | _ => False

/- RFC text (verbatim):
RFC 4254 5.1:
     The remote side then decides whether it can open the channel, and
     responds with either SSH_MSG_CHANNEL_OPEN_CONFIRMATION or
     SSH_MSG_CHANNEL_OPEN_FAILURE.
-/
/-- Over a party's trace: each OPEN_CONFIRMATION or OPEN_FAILURE it sends
answers a CHANNEL_OPEN it processed earlier with that sender channel and not
yet answered, and follows `OpenReplyOk` for what this party had requested by
then. That each open is answered is `openObligation`. -/
def OpenRepliesTraceOk (known : Bytes → Bool) (t : Trace) : Prop :=
  ∀ (j : Nat) m r, t[j]? = some (Ev.send m) → isOpenReply m = true → chanRecipient m = some r →
    ∃ i s w mp ty, i < j ∧ t[i]? = some (Ev.recv s (.channelOpen r w mp ty) .processed) ∧
      (∀ k m', i < k → k < j → t[k]? = some (Ev.send m') → isOpenReply m' = true →
        chanRecipient m' ≠ some r) ∧
      OpenReplyOk known (forwardStateOf (t.take i)) r ty m

/- RFC text (verbatim):
RFC 4254 5.1:
     When either side wishes to open a new channel, it allocates a local
     number for the channel.  It then sends the following message to the
     other side, and includes the local channel number and initial window
     size in the message.
-/
/-- One channel from one party's view: its local number `c`, the peer's
number `pc`, the trace position `b` at which it became open, and the window
and maximum packet size each side advertised (RFC 4254 §5.1). -/
structure ChanInfo where
  c : UInt32
  pc : UInt32
  b : Nat
  sendWin0 : UInt32
  peerMax : UInt32
  ownWin0 : UInt32
  ownMax : UInt32
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4254 5.1:
     When either side wishes to open a new channel, it allocates a local
     number for the channel.  It then sends the following message to the
     other side, and includes the local channel number and initial window
     size in the message.

RFC 4254 5.1:
     The 'recipient channel' is the channel number given in the original
     open request, and 'sender channel' is the channel number allocated by
     the other side.
-/
/-- RFC 4254 §5.1: the channel became open at `b`: this party sent
CHANNEL_OPEN with sender channel c (its latest open with that number) and at
`b` processed the confirmation with recipient c and sender pc; or it
processed CHANNEL_OPEN with sender channel pc (the latest with that number)
and at `b` sent the confirmation with recipient pc and sender c. The
'initial window size' and 'maximum packet size' of each message are the
advertising side's. -/
def ChannelAt (t : Trace) (ci : ChanInfo) : Prop :=
  (∃ i ty s h d, i < ci.b ∧
    t[i]? = some (Ev.send (.channelOpen ci.c ci.ownWin0 ci.ownMax ty)) ∧
    (∀ i' w' m' ty', i < i' → i' < ci.b → t[i']? ≠ some (Ev.send (.channelOpen ci.c w' m' ty'))) ∧
    t[ci.b]? = some (Ev.recv s (.channelOpenConfirmation ci.c ci.pc ci.sendWin0 ci.peerMax d) h) ∧
    h = Handling.processed) ∨
  (∃ i ty s h d, i < ci.b ∧
    t[i]? = some (Ev.recv s (.channelOpen ci.pc ci.sendWin0 ci.peerMax ty) h) ∧ h = Handling.processed ∧
    (∀ i' s' w' m' ty' h', i < i' → i' < ci.b →
      t[i']? ≠ some (Ev.recv s' (.channelOpen ci.pc w' m' ty') h')) ∧
    t[ci.b]? = some (Ev.send (.channelOpenConfirmation ci.pc ci.c ci.ownWin0 ci.ownMax d)))

/- RFC text (verbatim):
RFC 4254 5.3:
     When either party wishes to terminate the channel, it sends
     SSH_MSG_CHANNEL_CLOSE.  Upon receiving this message, a party MUST
     send back an SSH_MSG_CHANNEL_CLOSE unless it has already sent this
     message for the channel.  The channel is considered closed for a
     party when it has both sent and received SSH_MSG_CHANNEL_CLOSE, and
     the party may then reuse the channel number.  A party MAY send
     SSH_MSG_CHANNEL_CLOSE without having sent or received
     SSH_MSG_CHANNEL_EOF.
-/
/-- The events of a channel's life: up to and including the point where this
party has both sent and received CHANNEL_CLOSE (§5.3: then "the party may
reuse the channel number"). -/
def untilClosed (c pc : UInt32) : Bool → Bool → List Ev → List Ev
  | _, _, [] => []
  | sent, recvd, e :: r =>
    let sent' := sent || e == Ev.send (.channelClose pc)
    let recvd' := recvd || (match e with | .recv _ (.channelClose x) _ => x == c | _ => false)
    if sent' && recvd' then [e] else e :: untilClosed c pc sent' recvd' r

/- States no RFC rule: the events of a channel's life (see `untilClosed`). -/
def chanLife (t : Trace) (c pc : UInt32) (b : Nat) : List Ev := untilClosed c pc false false (t.drop (b + 1))

/- States no RFC rule: trace position helper. -/
/-- The position just after a channel's life. -/
def lifeEnd (t : Trace) (ci : ChanInfo) : Nat := ci.b + 1 + (chanLife t ci.c ci.pc ci.b).length

/- States no RFC rule: the channel is open for this party at a position (see `untilClosed`). -/
/-- The channel is open for this party at position j. -/
def ChanOpenAt (t : Trace) (ci : ChanInfo) (j : Nat) : Prop :=
  ChannelAt t ci ∧ ci.b < j ∧ j < lifeEnd t ci

/- States no RFC rule: trace helper. -/
/-- The channel's events before position j. -/
def lifeBefore (t : Trace) (ci : ChanInfo) (j : Nat) : List Ev := (t.take j).drop (ci.b + 1)

/- RFC text (verbatim):
RFC 4254 5.2:
     The window size specifies how many bytes the other party can send
     before it must wait for the window to be adjusted.  Both parties use
     the following message to adjust the window.

RFC 4254 5.2:
     After receiving this message, the recipient MAY send the given number
     of bytes more than it was previously allowed to send; the window size
     is incremented.  Implementations MUST correctly handle window sizes
     of up to 2^32 - 1 bytes.  The window MUST NOT be increased above
     2^32 - 1 bytes.
-/
/-- RFC 4254 §5.2, the peer's window as this party sees it before position
j: the window the peer advertised, "incremented" by every WINDOW_ADJUST this
party processed, and "decremented by the amount of data sent". -/
def sendWindowAt (t : Trace) (ci : ChanInfo) (j : Nat) : Int :=
  Int.ofNat ci.sendWin0.toNat +
  Int.ofNat ((lifeBefore t ci j).filterMap (fun e => match e with
      | .recv _ (.channelWindowAdjust r k) .processed => if r = ci.c then some k.toNat else none
      | _ => none)).sum -
  Int.ofNat ((lifeBefore t ci j).filterMap (fun e => match e with
      | .send m => if chanRecipient m = some ci.pc then some (dataLen m) else none
      | _ => none)).sum

/- RFC text (verbatim):
RFC 4254 5.2:
     The window size specifies how many bytes the other party can send
     before it must wait for the window to be adjusted.  Both parties use
     the following message to adjust the window.

RFC 4254 5.2:
     After receiving this message, the recipient MAY send the given number
     of bytes more than it was previously allowed to send; the window size
     is incremented.  Implementations MUST correctly handle window sizes
     of up to 2^32 - 1 bytes.  The window MUST NOT be increased above
     2^32 - 1 bytes.
-/
/-- This party's own window before position j: what it advertised, plus the
WINDOW_ADJUSTs it sent, minus the data it received. -/
def recvWindowAt (t : Trace) (ci : ChanInfo) (j : Nat) : Int :=
  Int.ofNat ci.ownWin0.toNat +
  Int.ofNat ((lifeBefore t ci j).filterMap (fun e => match e with
      | .send (.channelWindowAdjust r k) => if r = ci.pc then some k.toNat else none
      | _ => none)).sum -
  Int.ofNat ((lifeBefore t ci j).filterMap (fun e => match e with
      | .recv _ m _ => if chanRecipient m = some ci.c then some (dataLen m) else none
      | _ => none)).sum

/- RFC text (verbatim):
RFC 4254 5:
     Channels are flow-controlled.  No data may be sent to a channel until
     a message is received to indicate that window space is available.

RFC 4254 5.2:
     The maximum amount of data allowed is determined by the maximum
     packet size for the channel, and the current window size, whichever
     is smaller.  The window size is decremented by the amount of data
     sent.  Both parties MAY ignore all extra data sent after the allowed
     window is empty.

RFC 4254 5.2:
     After receiving this message, the recipient MAY send the given number
     of bytes more than it was previously allowed to send; the window size
     is incremented.  Implementations MUST correctly handle window sizes
     of up to 2^32 - 1 bytes.  The window MUST NOT be increased above
     2^32 - 1 bytes.

RFC 4254 5.3:
     When a party will no longer send more data to a channel, it SHOULD
     send SSH_MSG_CHANNEL_EOF.

RFC 4254 5.3:
     When either party wishes to terminate the channel, it sends
     SSH_MSG_CHANNEL_CLOSE.  Upon receiving this message, a party MUST
     send back an SSH_MSG_CHANNEL_CLOSE unless it has already sent this
     message for the channel.  The channel is considered closed for a
     party when it has both sent and received SSH_MSG_CHANNEL_CLOSE, and
     the party may then reuse the channel number.  A party MAY send
     SSH_MSG_CHANNEL_CLOSE without having sent or received
     SSH_MSG_CHANNEL_EOF.
-/
/-- RFC 4254 §5.1-§5.3, what a party sends on a channel. Every message that
names a recipient channel, other than the replies to CHANNEL_OPEN
(`OpenRepliesTraceOk`), goes to a channel that is open for this party.
"No data may be sent to a channel until a message is received to indicate
that window space is available"; "The maximum amount of data allowed is
determined by the maximum packet size for the channel, and the current window
size, whichever is smaller"; no data after this party's EOF or CLOSE on the
channel (see the header); "The window MUST NOT be increased above 2^32 - 1
bytes". -/
def ChanSendOk (t : Trace) : Prop :=
  ∀ (j : Nat) m r, t[j]? = some (Ev.send m) → chanRecipient m = some r → isOpenReply m = false →
    ∃ ci, ChanOpenAt t ci j ∧ ci.pc = r ∧
      (isDataMsg m = true →
        (dataLen m : Int) ≤ sendWindowAt t ci j ∧ dataLen m ≤ ci.peerMax.toNat ∧
        ∀ e ∈ lifeBefore t ci j, e ≠ Ev.send (.channelEof ci.pc) ∧ e ≠ Ev.send (.channelClose ci.pc)) ∧
      (∀ k, m = .channelWindowAdjust r k → recvWindowAt t ci j + k.toNat ≤ 2 ^ 32 - 1)

/- States no RFC rule: trace helper. -/
/-- An open this party sent with sender channel c is still awaiting its
reply at position j. -/
def openPendingSent (t : Trace) (c : UInt32) (j : Nat) : Prop :=
  ∃ i w mp ty, i < j ∧ t[i]? = some (Ev.send (.channelOpen c w mp ty)) ∧
    ∀ k s m h, i < k → k < j → t[k]? = some (Ev.recv s m h) → chanRecipient m = some c →
      isOpenReply m = false

/- States no RFC rule: message accessor. -/
/-- The local channel number a message allocates. -/
def localNumberOf : Msg → Option UInt32
  | .channelOpen c .. => some c
  | .channelOpenConfirmation _ c .. => some c
  | _ => none

/- RFC text (verbatim):
RFC 4254 5.1:
     When either side wishes to open a new channel, it allocates a local
     number for the channel.  It then sends the following message to the
     other side, and includes the local channel number and initial window
     size in the message.

RFC 4254 5.3:
     When either party wishes to terminate the channel, it sends
     SSH_MSG_CHANNEL_CLOSE.  Upon receiving this message, a party MUST
     send back an SSH_MSG_CHANNEL_CLOSE unless it has already sent this
     message for the channel.  The channel is considered closed for a
     party when it has both sent and received SSH_MSG_CHANNEL_CLOSE, and
     the party may then reuse the channel number.  A party MAY send
     SSH_MSG_CHANNEL_CLOSE without having sent or received
     SSH_MSG_CHANNEL_EOF.
-/
/-- RFC 4254 §5.1: "it allocates a local number for the channel"; RFC 4254
§5.3: "The channel is considered closed for a party when it has both sent and received
SSH_MSG_CHANNEL_CLOSE, and the party may then reuse the channel number". A
number is not reused while a channel with it is open for this party, or
while an open with it awaits its reply. -/
def ChanNumberOk (t : Trace) : Prop :=
  ∀ (j : Nat) m c, t[j]? = some (Ev.send m) → localNumberOf m = some c →
    (∀ ci, ChanOpenAt t ci j → ci.c ≠ c) ∧ ¬ openPendingSent t c j

/- RFC text (verbatim):
RFC 4254 5.4:
     If 'want reply' is FALSE, no response will be sent to the request.
     Otherwise, the recipient responds with either
     SSH_MSG_CHANNEL_SUCCESS, SSH_MSG_CHANNEL_FAILURE, or request-specific
     continuation messages.  If the request is not recognized or is not
     supported for the channel, SSH_MSG_CHANNEL_FAILURE is returned.
-/
/-- RFC 4254 §5.4: replies to channel requests on one channel. "If 'want
reply' is FALSE, no response will be sent"; otherwise SUCCESS, FAILURE or a
request-specific continuation; "If the request is not recognized or is not
supported for the channel, SSH_MSG_CHANNEL_FAILURE is returned"; replies on
one channel come in request order. -/
def wantReplyChanReqs (received : List Msg) : List ChanReq :=
  received.filterMap (fun m => match m with
    | .channelRequest _ true q => some q
    | _ => none)

/- States no RFC rule: message list accessor. -/
def chanReplies (sent : List Msg) : List Msg :=
  sent.filter (fun m => match m with | .channelSuccess _ | .channelFailure _ => true | _ => false)

/- RFC text (verbatim):
RFC 4254 5.4:
     If 'want reply' is FALSE, no response will be sent to the request.
     Otherwise, the recipient responds with either
     SSH_MSG_CHANNEL_SUCCESS, SSH_MSG_CHANNEL_FAILURE, or request-specific
     continuation messages.  If the request is not recognized or is not
     supported for the channel, SSH_MSG_CHANNEL_FAILURE is returned.

RFC 4254 4:
     In general, the reply messages do not include request type
     identifiers.  To make it possible for the originator of a request to
     identify to which request each reply refers, it is REQUIRED that
     replies to SSH_MSG_GLOBAL_REQUESTS MUST be sent in the same order as
     the corresponding request messages.  For channel requests, replies
     that relate to the same channel MUST also be replied to in the right
     order.  However, channel requests for distinct channels MAY be
     replied to out-of-order.
-/
def ChanRepliesOk (supported : ChanReq → Bool) (received sent : List Msg) : Prop :=
  (chanReplies sent).length ≤ (wantReplyChanReqs received).length ∧
  ∀ (i : Nat) q m, (wantReplyChanReqs received)[i]? = some q → (chanReplies sent)[i]? = some m →
    (∀ r, m = Msg.channelSuccess r → supported q)

/- States no RFC rule: trace helper. -/
/-- The requests processed on the channel and the SUCCESS / FAILURE replies
sent on it, among some of its events. -/
def chanRequestsIn (es : List Ev) (c : UInt32) : List Msg :=
  (processedMsgs es).filter (fun m => match m with | .channelRequest r _ _ => r == c | _ => false)

/- States no RFC rule: trace helper. -/
def chanRepliesIn (es : List Ev) (pc : UInt32) : List Msg :=
  (sentMsgs es).filter (fun m => match m with
    | .channelSuccess r | .channelFailure r => r == pc
    | _ => false)

end Ssh
