import SshConnection.Part3

namespace Ssh

/- States no RFC rule: trace helper. -/
def chanCloseIn (es : List Ev) (c pc : UInt32) : Bool :=
  es.any (fun e => match e with
    | .send (.channelClose r) => r == pc
    | .recv _ (.channelClose r) _ => r == c
    | _ => false)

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
/-- Over a party's trace, for every channel: at every point the replies sent
on it so far follow `ChanRepliesOk` for the requests processed on it so far.
That each is sent is `chanRequestObligation`. -/
def ChanRepliesTraceOk (supported : ChanReq → Bool) (t : Trace) : Prop :=
  ∀ ci, ChannelAt t ci → ∀ n, ci.b < n → n ≤ t.length →
    ChanRepliesOk supported (chanRequestsIn (chanLife (t.take n) ci.c ci.pc ci.b) ci.c)
      (chanRepliesIn (chanLife (t.take n) ci.c ci.pc ci.b) ci.pc)

/- RFC text (verbatim):
RFC 4254 6.5:
     Once the session has been set up, a program is started at the remote
     end.  The program can be a shell, an application program, or a
     subsystem with a host-independent name.  Only one of these requests
     can succeed per channel.
-/
/-- RFC 4254 §6.5: the three program-start requests. -/
def isProgramReq : ChanReq → Bool
  | .shell | .exec _ | .subsystem _ => true
  | _ => false

/- RFC text (verbatim):
RFC 4254 6.5:
     Once the session has been set up, a program is started at the remote
     end.  The program can be a shell, an application program, or a
     subsystem with a host-independent name.  Only one of these requests
     can succeed per channel.
-/
def AtMostOneProgram (received sent : List Msg) : Prop :=
  (((wantReplyChanReqs received).zip (chanReplies sent)).filter (fun (q, m) =>
    isProgramReq q && match m with | .channelSuccess _ => true | _ => false)).length ≤ 1

/- RFC text (verbatim):
RFC 4254 6.5:
     Once the session has been set up, a program is started at the remote
     end.  The program can be a shell, an application program, or a
     subsystem with a host-independent name.  Only one of these requests
     can succeed per channel.
-/
/-- RFC 4254 §6.5 projected onto wire acknowledgements. The full rule,
including silent starts, is `ProgramOutcomesOk`. Kept as a wire-level helper. -/
def AtMostOneProgramTraceOk (t : Trace) : Prop :=
  ∀ ci, ChannelAt t ci →
    AtMostOneProgram (chanRequestsIn (chanLife t ci.c ci.pc ci.b) ci.c)
      (chanRepliesIn (chanLife t ci.c ci.pc ci.b) ci.pc)

/- States no RFC rule: the channel type of a channel incarnation. -/
/-- RFC 4254 §5.1, §5.4: the type belongs to the channel incarnation,
including when a number has been reused after both CLOSE messages. -/
def channelTypeAt (t : Trace) (ci : ChanInfo) : Option ChanType :=
  match t[ci.b]? with
  | some (.recv _ (.channelOpenConfirmation ..) .processed) =>
    ((sentMsgs (t.take ci.b)).filterMap (fun m => match m with
      | .channelOpen c _ _ ty => if c = ci.c then some ty else none
      | _ => none)).getLast?
  | some (.send (.channelOpenConfirmation ..)) =>
    ((processedMsgs (t.take ci.b)).filterMap (fun m => match m with
      | .channelOpen pc _ _ ty => if pc = ci.pc then some ty else none
      | _ => none)).getLast?
  | _ => none

/- States no RFC rule: which side opened the session channel. -/
/-- RFC 4254 §6.8: client and server in the session rules mean the session
originator and its peer, independently of their transport roles. -/
def originatedSession (t : Trace) (ci : ChanInfo) : Bool :=
  match t[ci.b]? with
  | some (.recv _ (.channelOpenConfirmation ..) .processed) => true
  | _ => false

/- RFC text (verbatim):
RFC 4254 6.2:
     The 'encoded terminal modes' are described in Section 8.  Zero
     dimension parameters MUST be ignored.  The character/row dimensions
     override the pixel dimensions (when nonzero).  Pixel dimensions refer
     to the drawable area of the window.
-/
/-- RFC 4254 §6.2, §6.7: an effective terminal dimension records its unit,
so a character dimension cannot accidentally be interpreted as pixels. -/
inductive TerminalDimension where
  | characters (value : UInt32)
  | pixels (value : UInt32)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4254 6.2:
     The 'encoded terminal modes' are described in Section 8.  Zero
     dimension parameters MUST be ignored.  The character/row dimensions
     override the pixel dimensions (when nonzero).  Pixel dimensions refer
     to the drawable area of the window.
-/
/-- RFC 4254 §6.2: zero dimensions do not change the previous value;
nonzero character dimensions take precedence over pixel dimensions. -/
def terminalDimension (old : Option TerminalDimension) (cells pixels : UInt32) : Option TerminalDimension :=
  if cells != 0 then some (.characters cells)
  else if pixels != 0 then some (.pixels pixels)
  else old

/- RFC text (verbatim):
RFC 4254 6.2:
     The 'encoded terminal modes' are described in Section 8.  Zero
     dimension parameters MUST be ignored.  The character/row dimensions
     override the pixel dimensions (when nonzero).  Pixel dimensions refer
     to the drawable area of the window.
-/
/-- RFC 4254 §6.2, §6.7: terminal width and height, initially unspecified. -/
abbrev TerminalSize := Option TerminalDimension × Option TerminalDimension

/- RFC text (verbatim):
RFC 4254 6.2:
     The 'encoded terminal modes' are described in Section 8.  Zero
     dimension parameters MUST be ignored.  The character/row dimensions
     override the pixel dimensions (when nonzero).  Pixel dimensions refer
     to the drawable area of the window.

RFC 4254 6.7:
     When the window (terminal) size changes on the client side, it MAY
     send a message to the other side to inform it of the new dimensions.
-/
/-- RFC 4254 §6.2, §6.7: the informational size after accepting a size request. -/
def terminalSizeAfter (old : TerminalSize) : ChanReq → TerminalSize
  | .ptyReq _ c r w h _ | .windowChange c r w h =>
    (terminalDimension old.1 c w, terminalDimension old.2 r h)
  | _ => old

/- States no RFC rule: a checked example. -/
/-- RFC 4254 §6.2: zero is ignored and character dimensions override pixels. -/
example : terminalDimension (some (.pixels 640)) 0 0 = some (.pixels 640) ∧
    terminalDimension (some (.pixels 640)) 80 1024 = some (.characters 80) := by decide

/- RFC text (verbatim):
RFC 4254 5.4:
     If 'want reply' is FALSE, no response will be sent to the request.
     Otherwise, the recipient responds with either
     SSH_MSG_CHANNEL_SUCCESS, SSH_MSG_CHANNEL_FAILURE, or request-specific
     continuation messages.  If the request is not recognized or is not
     supported for the channel, SSH_MSG_CHANNEL_FAILURE is returned.

RFC 4254 6.5:
     This message will request that the server start the execution of the
     given command.  The 'command' string may contain a path.  Normal
     precautions MUST be taken to prevent the execution of unauthorized
     commands.
-/
/-- RFC 4254 §5.4, §6.5: actual request outcomes, including requests with no
reply. They describe whether the requested action succeeded, not merely
whether a reply packet was emitted. Every processed request has one outcome. -/
def ChannelOutcomesOk (supported : ChanReq → Bool) (authorized : ChanReq → Bool)
    (t : Trace) (outcomes : List (Nat × Bool)) : Prop :=
  outcomes.map Prod.fst = (indexed t).filterMap (fun (i, e) => match e with
    | .recv _ (.channelRequest ..) .processed => some i
    | _ => none) ∧
  (∀ i ok, (i, ok) ∈ outcomes → ∀ s c w q,
    t[i]? = some (Ev.recv s (.channelRequest c w q) .processed) →
    (ok = true → supported q = true ∧
      (isProgramReq q = true → authorized q = true)) ∧
    ∀ ci, ChanOpenAt t ci i → ci.c = c →
      ∀ j reply, (chanRepliesIn (chanLife t ci.c ci.pc ci.b) ci.pc)[j]? = some reply →
        j = (wantReplyChanReqs (chanRequestsIn ((t.take i).drop (ci.b + 1)) ci.c)).length →
        w = true → (reply = .channelSuccess ci.pc ↔ ok = true))

/- RFC text (verbatim):
RFC 4254 6.5:
     Once the session has been set up, a program is started at the remote
     end.  The program can be a shell, an application program, or a
     subsystem with a host-independent name.  Only one of these requests
     can succeed per channel.
-/
/-- RFC 4254 §6.5: at most one actual shell, exec or subsystem start,
whether or not the originator requested acknowledgement. -/
def ProgramOutcomesOk (t : Trace) (outcomes : List (Nat × Bool)) : Prop :=
  ∀ ci, ChannelAt t ci →
    (outcomes.filter (fun (i, ok) => ok && ci.b < i && i < lifeEnd t ci &&
      match t[i]? with
      | some (.recv _ (.channelRequest c _ q) .processed) => c == ci.c && isProgramReq q
      | _ => false)).length ≤ 1

/- RFC text (verbatim):
RFC 4254 6.2:
     The 'encoded terminal modes' are described in Section 8.  Zero
     dimension parameters MUST be ignored.  The character/row dimensions
     override the pixel dimensions (when nonzero).  Pixel dimensions refer
     to the drawable area of the window.

RFC 4254 6.7:
     When the window (terminal) size changes on the client side, it MAY
     send a message to the other side to inform it of the new dimensions.
-/
/-- RFC 4254 §6.2, §6.7: the observed terminal metadata at each trace
boundary changes only for a successful size request on that channel. -/
def TerminalTraceOk (t : Trace) (outcomes : List (Nat × Bool))
    (sizes : Nat → UInt32 → TerminalSize) : Prop :=
  ∀ ci, ChannelAt t ci → ∀ i, ci.b < i → i < lifeEnd t ci →
    sizes (i + 1) ci.c =
      match t[i]? with
      | some (.recv _ (.channelRequest c _ q) .processed) =>
        if c = ci.c ∧ (i, true) ∈ outcomes then terminalSizeAfter (sizes i ci.c) q
        else sizes i ci.c
      | _ => sizes i ci.c

/- RFC text (verbatim):
RFC 4254 6.9:
     A signal can be delivered to the remote process/service using the
     following message.  Some systems may not implement signals, in which
     case they SHOULD ignore this message.

RFC 4254 6.2:
     The client SHOULD ignore pty requests.

RFC 4254 5.4:
     If 'want reply' is FALSE, no response will be sent to the request.
     Otherwise, the recipient responds with either
     SSH_MSG_CHANNEL_SUCCESS, SSH_MSG_CHANNEL_FAILURE, or request-specific
     continuation messages.  If the request is not recognized or is not
     supported for the channel, SSH_MSG_CHANNEL_FAILURE is returned.
-/
/-- RFC 4254 §6.2, §6.5, §6.8-§6.10: permitted ignoring of session
requests and notifications. The role here is the session role, not the
transport role. A signal can be ignored by a system without signals. -/
def SessionIgnorable (t : Trace) (i : Nat) (m : Msg) : Prop :=
  ∃ ci r w q, ChanOpenAt t ci i ∧ ci.c = r ∧ channelTypeAt t ci = some .session ∧
    m = .channelRequest r w q ∧ w = false ∧
    ((match q with | .signal _ => True | _ => False) ∨
      (originatedSession t ci = true ∧
        (match q with
         | .ptyReq .. | .shell | .exec _ | .subsystem _ | .xonXoff _ |
           .exitStatus _ | .exitSignal .. => True
         | _ => False)))

/- RFC text (verbatim):
RFC 4254 7.1:
     The 'address to bind' and 'port number to bind' specify the IP
     address (or domain name) and port on which connections for forwarding
     are to be accepted.  Some strings used for 'address to bind' have
     special-case semantics.

RFC 4254 7.1:
     o  "" means that connections are to be accepted on all protocol
        families supported by the SSH implementation.

RFC 4254 7.1:
     o  "0.0.0.0" means to listen on all IPv4 addresses.

RFC 4254 7.1:
     o  "::" means to listen on all IPv6 addresses.

RFC 4254 7.1:
     o  "localhost" means to listen on all protocol families supported by
        the SSH implementation on loopback addresses only ([RFC3330] and
        [RFC3513]).

RFC 4254 7.1:
     o  "127.0.0.1" and "::1" indicate listening on the loopback
        interfaces for IPv4 and IPv6, respectively.
-/
/-- RFC 4254 §7.1: bind addresses carry these distinct listener scopes.
An ordinary address or domain name is resolved by the host network layer. -/
inductive BindScope where
  | allFamilies | allIpv4 | allIpv6 | loopbackFamilies | loopbackIpv4 | loopbackIpv6
  | host (address : Bytes)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4254 7.1:
     The 'address to bind' and 'port number to bind' specify the IP
     address (or domain name) and port on which connections for forwarding
     are to be accepted.  Some strings used for 'address to bind' have
     special-case semantics.

RFC 4254 7.1:
     o  "" means that connections are to be accepted on all protocol
        families supported by the SSH implementation.

RFC 4254 7.1:
     o  "0.0.0.0" means to listen on all IPv4 addresses.

RFC 4254 7.1:
     o  "::" means to listen on all IPv6 addresses.

RFC 4254 7.1:
     o  "localhost" means to listen on all protocol families supported by
        the SSH implementation on loopback addresses only ([RFC3330] and
        [RFC3513]).

RFC 4254 7.1:
     o  "127.0.0.1" and "::1" indicate listening on the loopback
        interfaces for IPv4 and IPv6, respectively.
-/
/-- RFC 4254 §7.1: the special bind address strings and their meanings. -/
def bindScope (address : Bytes) : BindScope :=
  if address = [] then .allFamilies
  else if address = nm "0.0.0.0" then .allIpv4
  else if address = nm "::" then .allIpv6
  else if address = nm "localhost" then .loopbackFamilies
  else if address = nm "127.0.0.1" then .loopbackIpv4
  else if address = nm "::1" then .loopbackIpv6
  else .host address

/- RFC text (verbatim):
RFC 4254 7.1:
     If a client passes 0 as port number to bind and has 'want reply' as
     TRUE, then the server allocates the next available unprivileged port
     number and replies with the following message; otherwise, there is no
     response-specific data.
-/
/-- RFC 4254 §4, §7.1: the observed result of each global request, and
the actual bound port for successful forwarding. A no-reply request still
has an outcome and changes listener state when it succeeds. -/
structure GlobalOutcome where
  pos : Nat
  succeeded : Bool
  boundPort : UInt32
  /-- RFC 4254 §7.1: actual listener scope installed by the request. -/
  scope : BindScope := .allFamilies
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4254 4:
     The recipient will respond to this message with
     SSH_MSG_REQUEST_SUCCESS or SSH_MSG_REQUEST_FAILURE if 'want reply' is
     TRUE.

RFC 4254 7.1:
     If a client passes 0 as port number to bind and has 'want reply' as
     TRUE, then the server allocates the next available unprivileged port
     number and replies with the following message; otherwise, there is no
     response-specific data.
-/
/-- RFC 4254 §4, §7.1: every processed request has one actual outcome;
acknowledgements agree with those outcomes and with the actual bound port.
Dynamic allocation uses an available unprivileged TCP port. Availability is
an observation of the host network at the time the request is handled. -/
def GlobalOutcomesOk (supported : GlobalReq → Bool) (portAvailable : Nat → Bytes → UInt32 → Bool)
    (t : Trace) (outcomes : List GlobalOutcome) : Prop :=
  outcomes.map GlobalOutcome.pos = (indexed t).filterMap (fun (i, e) => match e with
    | .recv _ (.globalRequest ..) .processed => some i
    | _ => none) ∧
  ∀ o ∈ outcomes, ∀ s w req, t[o.pos]? = some (Ev.recv s (.globalRequest w req) .processed) →
    (o.succeeded = true → supported req = true ∧
      match req with
      | .tcpipForward a p =>
        o.scope = bindScope a ∧
        portAvailable o.pos a o.boundPort = true ∧ o.boundPort.toNat ≤ 65535 ∧
        (if p = 0 then w = true → 1024 ≤ o.boundPort.toNat else o.boundPort = p)
      | _ => True) ∧
    (w = true → ∀ reply,
      (globalReplies (sentMsgs t))[(wantReplyGlobals (processedMsgs (t.take o.pos))).length]? = some reply →
      ((∃ data, reply = .requestSuccess data) ↔ o.succeeded = true) ∧
      (req = .tcpipForward (match req with | .tcpipForward a _ => a | _ => []) 0 →
        o.succeeded = true → reply = .requestSuccess (encU32 o.boundPort)))

/- States no RFC rule: address spelling helper. -/
/-- RFC 4254 §7.2: the numeric IPv4 value for comparing address spellings. -/
def ipv4Value (a : Bytes) : List Nat :=
  (splitOnByte 46 a).map (fun part => part.foldl (fun n b => 10 * n + (b.toNat - 48)) 0)

/- States no RFC rule: address spelling helper (RFC 4291 2.2 text representation). -/
/-- RFC 4291 §2.2, used by RFC 4254 §7.1-§7.2: expand a validated IPv6
address to its eight sixteen-bit words, including an embedded IPv4 tail. -/
def ipv6Value (a : Bytes) : List Nat :=
  let parts := splitOnByte 58 a
  let parts := if a.head? = some 58 then parts.drop 1 else parts
  let parts := if a.getLast? = some 58 then parts.dropLast else parts
  let words := fun p =>
    if numericIpv4 p then
      let octets := ipv4Value p
      [256 * octets.getD 0 0 + octets.getD 1 0, 256 * octets.getD 2 0 + octets.getD 3 0]
    else if p.isEmpty then []
    else [p.foldl (fun n b => 16 * n +
      (if isDigit b then b.toNat - 48 else if b < 97 then b.toNat - 55 else b.toNat - 87)) 0]
  let count := ((parts.map words).map List.length).sum
  (parts.map (fun p => if p.isEmpty then List.replicate (8 - count) 0 else words p)).flatten

/- States no RFC rule: address comparison helper. -/
/-- RFC 4254 §7.1: semantic equality of numeric IP address spellings. -/
def sameAddress (a b : Bytes) : Bool :=
  (numericIpv4 a && numericIpv4 b && ipv4Value a == ipv4Value b) ||
  (numericIpv6 a && numericIpv6 b && ipv6Value a == ipv6Value b)

/- States no RFC rule: address comparison helper. -/
/-- RFC 4254 §7.1 and RFC 1034 §3.1: bind targets compare numeric addresses
by value and DNS names without
case or the optional final root dot. Distinct DNS aliases need not identify
the same listener, even if they currently resolve to the same address. -/
def sameBindAddress (a b : Bytes) : Bool :=
  let dnsName := fun («name» : Bytes) =>
    (if «name».getLast? = some 46 then «name».dropLast else «name»).map
      (fun c => if 65 ≤ c && c ≤ 90 then c + 32 else c)
  a == b || sameAddress a b ||
    (validHostFqdn a && validHostFqdn b && dnsName a == dnsName b)

/- RFC text (verbatim):
RFC 4254 7.1:
     A port forwarding can be canceled with the following message.  Note
     that channel open requests may be received until a reply to this
     message is received.
-/
/-- RFC 4254 §7.1-§7.2: a successful forwarding remains active until a
successful cancellation for the same address and bound port. -/
def ActiveForward (t : Trace) (outcomes : List GlobalOutcome) (j : Nat) (port : UInt32)
    (scope : BindScope) : Prop :=
  ∃ o ∈ outcomes, ∃ s w a p, o.pos < j ∧ o.succeeded = true ∧ o.boundPort = port ∧
    o.scope = scope ∧
    t[o.pos]? = some (Ev.recv s (.globalRequest w (.tcpipForward a p)) .processed) ∧
    ¬ ∃ cancel ∈ outcomes, ∃ s' w' cancelAddress,
      o.pos < cancel.pos ∧ cancel.pos < j ∧ cancel.succeeded = true ∧
      sameBindAddress a cancelAddress = true ∧
      t[cancel.pos]? = some (Ev.recv s' (.globalRequest w' (.cancelTcpipForward cancelAddress port)) .processed)

/- States no RFC rule: a checked example. -/
/-- RFC 4291 §2.2 equivalent IPv6 spellings used by RFC 4254 §7.1. -/
example : sameAddress (nm "::1") (nm "0:0:0:0:0:0:0:1") = true ∧
    sameAddress (nm "::ffff:192.0.2.1") (nm "0:0:0:0:0:ffff:c000:201") = true := by decide

/- RFC text (verbatim):
RFC 4254 7.1:
     The 'address to bind' and 'port number to bind' specify the IP
     address (or domain name) and port on which connections for forwarding
     are to be accepted.  Some strings used for 'address to bind' have
     special-case semantics.

RFC 4254 7.1:
     o  "" means that connections are to be accepted on all protocol
        families supported by the SSH implementation.

RFC 4254 7.1:
     o  "0.0.0.0" means to listen on all IPv4 addresses.

RFC 4254 7.1:
     o  "::" means to listen on all IPv6 addresses.

RFC 4254 7.1:
     o  "localhost" means to listen on all protocol families supported by
        the SSH implementation on loopback addresses only ([RFC3330] and
        [RFC3513]).

RFC 4254 7.1:
     o  "127.0.0.1" and "::1" indicate listening on the loopback
        interfaces for IPv4 and IPv6, respectively.
-/
/-- RFC 4254 §7.1: the connected address belongs to the actual listener
scope. Only ordinary domain resolution is external; wildcard and loopback
semantics cannot be overridden by that resolver. -/
def BindScope.accepts (resolve : Bytes → List Bytes) (address : Bytes) : BindScope → Bool
  | .allFamilies => numericIpv4 address || numericIpv6 address
  | .allIpv4 => numericIpv4 address
  | .allIpv6 => numericIpv6 address
  | .loopbackFamilies =>
    (numericIpv4 address && (ipv4Value address).head? == some 127) ||
    sameAddress address (nm "::1")
  | .loopbackIpv4 => sameAddress address (nm "127.0.0.1")
  | .loopbackIpv6 => sameAddress address (nm "::1")
  | .host «name» =>
    if numericIpv4 «name» || numericIpv6 «name» then sameAddress address «name»
    else (resolve «name»).any (sameAddress address)

/- RFC text (verbatim):
RFC 4254 7.2:
     When a connection comes to a port for which remote forwarding has
     been requested, a channel is opened to forward the port to the other
     side.
-/
/-- RFC 4254 §7.2: outgoing forwarded channels originate from an active
remote forwarding at the connected address and port. Session closure does
not enter this condition. -/
def ForwardSendOk (resolve : Bytes → List Bytes) (t : Trace) (outcomes : List GlobalOutcome) : Prop :=
  ∀ j c w mp a p oa op, t[j]? = some (Ev.send (.channelOpen c w mp (.forwardedTcpip a p oa op))) →
    ∃ scope, ActiveForward t outcomes j p scope ∧ scope.accepts resolve a = true

/- RFC text (verbatim):
RFC 4254 6.3.2:
     X11 channels are opened with a channel open request.  The resulting
     channels are independent of the session, and closing the session
     channel does not close the forwarded X11 channels.

RFC 4254 6.3.1:
     It is RECOMMENDED that the 'x11 authentication cookie' that is sent
     be a fake, random cookie, and that the cookie be checked and replaced
     by the real cookie when a connection request is received.

RFC 4254 6.3.1:
     If 'single connection' is TRUE, only a single connection should be
     forwarded.  No more connections will be forwarded after the first, or
     after the session channel has been closed.
-/
/-- RFC 4254 §6.3: every outgoing X11 channel identifies the successful
request whose forwarding it uses. A single-connection grant is consumed
once; closing the session stops new opens but does not close existing X11
channels. These are actual source associations, not a fresh choice per rule. -/
def X11SendOk (t : Trace) (outcomes : List (Nat × Bool)) (origins : List (Nat × Nat)) : Prop :=
  origins.map Prod.fst = (indexed t).filterMap (fun (i, e) => match e with
    | .send (.channelOpen _ _ _ (.x11 ..)) => some i
    | _ => none) ∧
  ∀ j i, (j, i) ∈ origins → ∃ ci s w single proto cookie screen,
    i < j ∧ (i, true) ∈ outcomes ∧ ChanOpenAt t ci i ∧
    channelTypeAt t ci = some .session ∧
    t[i]? = some (Ev.recv s (.channelRequest ci.c w (.x11Req single proto cookie screen)) .processed) ∧
    ChanOpenAt t ci j ∧
    (single = true → (origins.filter (fun pair => pair.2 = i)).length ≤ 1)

/- RFC text (verbatim):
RFC 4253 6:
     The minimum size of a packet is 16 (or the cipher block size,
     whichever is larger) bytes (plus 'mac').  Implementations SHOULD
     decrypt the length after receiving the first 8 (or cipher block size,
     whichever is larger) bytes of a packet.

RFC 4253 6:
        random padding
           Arbitrary-length padding, such that the total length of
           (packet_length || padding_length || payload || random padding)
           is a multiple of the cipher block size or 8, whichever is
           larger.  There MUST be at least four bytes of padding.  The
           padding SHOULD consist of random bytes.  The maximum amount of
           padding is 255 bytes.
-/
/-- The smallest transport packet (RFC 4253 §6) for a payload of
`payloadLen` bytes under framing `f`: at least four bytes of padding, total
a multiple of the alignment and at least 16 or the block size, plus the MAC. -/
def minPacketTotal (f : Framing) (payloadLen : Nat) : Nat :=
  let base := max (5 + payloadLen + 4) (max 16 f.blockSize)
  (base + f.align - 1) / f.align * f.align + f.macLen

/- RFC text (verbatim):
RFC 4253 6.2:
     The "zlib" compression is described in [RFC1950] and in [RFC1951].
     The compression context is initialized after each key exchange, and
     is passed from one packet to the next, with only a partial flush
     being performed at the end of each packet.  A partial flush means
     that the current compressed block is ended and all data will be
     output.  If the current block is not a stored block, one or more
     empty blocks are added after the current block to ensure that there
     are at least 8 bits, counting from the start of the end-of-block code
     of the current block to the end of the packet payload.
-/
/-- RFC 4253 §6.2: a valid compression history starts with a fresh context
and each compressed payload continues the preceding history. -/
def CompressionHistoryOk (P : Prims) (z : CompAlg) (inputs outputs : List Bytes) : Prop :=
  inputs.length = outputs.length ∧ ∀ i input output,
    inputs[i]? = some input → outputs[i]? = some output →
    CompressOk P z (inputs.take i) (outputs.take i) input output

/- RFC text (verbatim):
RFC 4254 5.1:
     The 'channel type' is a name, as described in [SSH-ARCH] and
     [SSH-NUMBERS], with similar extension mechanisms.  The 'sender
     channel' is a local identifier for the channel used by the sender of
     this message.  The 'initial window size' specifies how many bytes of
     channel data can be sent to the sender of this message without
     adjusting the window.  The 'maximum packet size' specifies the
     maximum size of an individual data packet that can be sent to the
     sender.  For example, one might want to use smaller packets for
     interactive connections to get better interactive response on slow
     links.

RFC 4254 5.2:
     Implementations are expected to have some limit on the SSH transport
     layer packet size (any limit for received packets MUST be 32768 bytes
     or larger, as described in [SSH-TRANS]).  The implementation of the
     SSH connection layer
     o  MUST NOT advertise a maximum packet size that would result in
        transport packets larger than its transport layer is willing to
        receive.
-/
/-- RFC 4254 §5.2 and RFC 4253 §6-§6.2: every data message allowed by the
advertised maximum can be carried within the receive transport's limits,
under every valid prior compression context. Padding and compressed bytes
are RFC-allowed choices; no particular compressor or guessed expansion
bound is imposed. Both ordinary and extended data include their SSH field
overhead. The sender's actual encoding must separately fit its own and its
peer's transport limits in `ConnOk`. -/
def MaxPacketAdvertOk (P : Prims) (L : Limits) (s : EpochState) (maxPacket : Nat) : Prop :=
  13 + maxPacket ≤ L.payload ∧
  ∀ inputs outputs, CompressionHistoryOk P s.comp inputs outputs →
    ∀ (recipient code : UInt32) data, data.length ≤ maxPacket →
      ∀ m ∈ [Msg.channelData recipient data, Msg.channelExtendedData recipient code data],
        ∃ compressed unenc mac,
          CompressOk P s.comp inputs outputs (encodeMsg m) compressed ∧
          SendPacket (s.framing P) L.total (seqNo inputs.length) compressed unenc mac

/- States no RFC rule: message accessor. -/
def advertisedMax : Msg → Option UInt32
  | .channelOpen _ _ mp _ => some mp
  | .channelOpenConfirmation _ _ _ mp _ => some mp
  | _ => none

/-! ## RFC 4253 §7-§9 over a party's trace: key exchanges -/

/- States no RFC rule: message test. -/
def isKexinitMsg : Msg → Bool
  | .kexinit _ => true
  | _ => false

/- States no RFC rule: message test. -/
def isNewkeysMsg : Msg → Bool
  | .newkeys => true
  | _ => false

/- States no RFC rule: message accessor. -/
def kexinitOf : Msg → Option KexInit
  | .kexinit k => some k
  | _ => none

/- States no RFC rule: trace accessor. -/
def sendPositions (t : Trace) (p : Msg → Bool) : List Nat :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .send m => if p m then some i else none
    | _ => none)

/- States no RFC rule: trace accessor. -/
def recvPositions (t : Trace) (p : Msg → Bool) : List Nat :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .recv _ m _ => if p m then some i else none
    | _ => none)

/- RFC text (verbatim):
RFC 4253 7.1:
     Once a party has sent a SSH_MSG_KEXINIT message for key exchange or
     re-exchange, until it has sent a SSH_MSG_NEWKEYS message (Section
     7.3), it MUST NOT send any messages other than:

     o  Transport layer generic messages (1 to 19) (but
        SSH_MSG_SERVICE_REQUEST and SSH_MSG_SERVICE_ACCEPT MUST NOT be
        sent);

     o  Algorithm negotiation messages (20 to 29) (but further
        SSH_MSG_KEXINIT messages MUST NOT be sent);

     o  Specific key exchange method messages (30 to 49).

RFC 4253 9:
     Key re-exchange is started by sending an SSH_MSG_KEXINIT packet when
     not already doing a key exchange (as described in Section 7.1).  When
     this message is received, a party MUST respond with its own
     SSH_MSG_KEXINIT message, except when the received SSH_MSG_KEXINIT
     already was a reply.  Either party MAY initiate the re-exchange, but
     roles MUST NOT be changed (i.e., the server remains the server, and
     the client remains the client).
-/
/-- Key exchange k (from 0) pairs this party's k-th KEXINIT with the peer's
k-th KEXINIT: each side sends one KEXINIT per exchange (§7.1: "further
SSH_MSG_KEXINIT messages MUST NOT be sent"), and "roles MUST NOT be changed"
(§9), so the client's KEXINIT is always I_C. -/
def ownKexinit (t : Trace) (k : Nat) : Option KexInit := ((sentMsgs t).filterMap kexinitOf)[k]?

/- States no RFC rule: trace accessor. -/
def peerKexinit (t : Trace) (k : Nat) : Option (Nat × KexInit) :=
  ((recvSeqMsgs t).filterMap (fun (s, m) => (kexinitOf m).map (fun ki => (s, ki))))[k]?

/- States no RFC rule: trace accessor. -/
/-- This party's window in exchange k: from its k-th KEXINIT to its k-th
NEWKEYS, or the end of the trace. -/
def ownWindow (t : Trace) (k : Nat) : Option (Nat × Nat) :=
  ((sendPositions t isKexinitMsg)[k]?).map (fun s => (s, ((sendPositions t isNewkeysMsg)[k]?).getD t.length))

/- States no RFC rule: trace accessor. -/
/-- The peer's window in exchange k, in receive order. -/
def peerWindow (t : Trace) (k : Nat) : Option (Nat × Nat) :=
  ((recvPositions t isKexinitMsg)[k]?).map (fun s => (s, ((recvPositions t isNewkeysMsg)[k]?).getD t.length))

/- States no RFC rule: trace accessor. -/
/-- The client's and the server's KEXINIT of exchange k. -/
def kexPairMsgs (side : Side) (t : Trace) (k : Nat) : Option (KexInit × KexInit) := do
  let o ← ownKexinit t k
  let (_, p) ← peerKexinit t k
  pure (if side = .client then (o, p) else (p, o))

/- States no RFC rule: trace accessor. -/
def negAt (side : Side) (t : Trace) (k : Nat) : Option (Except NegotiationFailure Negotiated) :=
  (kexPairMsgs side t k).map (fun (c, s) => negotiate rfcCaps c s)

/- States no RFC rule: trace accessor. -/
/-- The position at which both KEXINITs of exchange k are in the trace. -/
def pairKnownAt (t : Trace) (k : Nat) : Option Nat := do
  let (a, _) ← ownWindow t k
  let (b, _) ← peerWindow t k
  pure (max a b)

/- States no RFC rule: trace accessor. -/
def nextSend (t : Trace) (j : Nat) : Option (Nat × Msg) :=
  (indexed t).findSome? (fun (i, e) => match e with
    | .send m => if j < i then some (i, m) else none
    | _ => none)

/- States no RFC rule: trace accessor. -/
def nextRecv (t : Trace) (j : Nat) : Option (Nat × Msg × Handling) :=
  (indexed t).findSome? (fun (i, e) => match e with
    | .recv _ m h => if j < i then some (i, m, h) else none
    | _ => none)

/- RFC text (verbatim):
RFC 5656 4:
     The Elliptic Curve Diffie-Hellman (ECDH) key exchange method
     generates a shared secret from an ephemeral local elliptic curve
     private key and ephemeral remote elliptic curve public key.  This key
     exchange method provides explicit server authentication as defined in
     [RFC4253] using a signature on the exchange hash.  Every compliant
     SSH ECC implementation MUST implement ECDH key exchange.

RFC 5656 4:
     The family of key exchange method names defined for use with this key
     exchange can be found in Section 6.3.  Algorithm negotiation chooses
     the public key algorithm to be used for signing and the method name
     of the key exchange.  The method name of the key exchange chosen
     determines the elliptic curve domain parameters and hash function to
     be used in the remainder of this section.

RFC 8731 3:
     The key exchange procedure is similar to the ECDH method described in
     Section 4 of [RFC5656], though with a different wire encoding used
     for public values and the final shared secret.  Public ephemeral keys
     are encoded for transmission as standard SSH strings.
-/
/- States no RFC rule: classifies a key exchange method name. -/
def kexKind (kex : Bytes) : KexMethodCtx :=
  if (dhGroupOf kex).isSome then .dh else if (ecdhCurveOf kex).isSome then .ecdh
  else if (gexHashOf kex).isSome then .gex else .other

/- RFC text (verbatim):
RFC 4253 7.1:
     The first algorithm in each name-list MUST be the preferred (guessed)
     algorithm.  Each name-list MUST contain at least one algorithm name.

RFC 4253 7.1:
        first_kex_packet_follows
           Indicates whether a guessed key exchange packet follows.  If a
           guessed packet will be sent, this MUST be TRUE.  If no guessed
           packet will be sent, this MUST be FALSE.

RFC 4253 8:
     1. C generates a random number x (1 < x < q) and computes
        e = g^x mod p.  C sends e to S.
-/
/-- §7.1 "The first algorithm in each name-list MUST be the preferred
(guessed) algorithm"; a guessed packet is the first message of that
algorithm that this side sends. Under the DH methods that is the client's
KEXDH_INIT with e = g^x mod p (§8 step 1); the server sends nothing first,
so it has no guessed packet. The first messages of other methods are
outside this spec. -/
/- RFC text (verbatim):
RFC 5656 4:
     The Elliptic Curve Diffie-Hellman (ECDH) key exchange method
     generates a shared secret from an ephemeral local elliptic curve
     private key and ephemeral remote elliptic curve public key.  This key
     exchange method provides explicit server authentication as defined in
     [RFC4253] using a signature on the exchange hash.  Every compliant
     SSH ECC implementation MUST implement ECDH key exchange.

RFC 5656 4:
     The family of key exchange method names defined for use with this key
     exchange can be found in Section 6.3.  Algorithm negotiation chooses
     the public key algorithm to be used for signing and the method name
     of the key exchange.  The method name of the key exchange chosen
     determines the elliptic curve domain parameters and hash function to
     be used in the remainder of this section.

RFC 8731 3:
     The key exchange procedure is similar to the ECDH method described in
     Section 4 of [RFC5656], though with a different wire encoding used
     for public values and the final shared secret.  Public ephemeral keys
     are encoded for transmission as standard SSH strings.
-/
def GuessPacketOk (side : Side) (preferred : Option Bytes) (m : Msg) : Prop :=
  match preferred.bind dhGroupOf, preferred.bind ecdhCurveOf with
  | some G, _ => side = .client ∧ ∃ x e, m = .kexdhInit e ∧ ClientDhOk G x e
  | none, some _ => side = .client ∧ ∃ q, m = .kexEcdhInit q
  | none, none =>
    if (preferred.bind gexHashOf).isSome then
      side = .client ∧ ((∃ n, m = .kexGexRequestOld n) ∨ ∃ a n b, m = .kexGexRequest a n b)
    else isKexMethodSpecific (msgNum m) = true

/- RFC text (verbatim):
RFC 4253 7.1:
        first_kex_packet_follows
           Indicates whether a guessed key exchange packet follows.  If a
           guessed packet will be sent, this MUST be TRUE.  If no guessed
           packet will be sent, this MUST be FALSE.
-/
/-- §7.1 first_kex_packet_follows: "If a guessed packet will be sent, this
MUST be TRUE. If no guessed packet will be sent, this MUST be FALSE." TRUE:
the next message this party sends after its KEXINIT is the guessed packet.
FALSE: in this exchange it sends no key exchange method message (30-49)
before it has received the peer's KEXINIT, so nothing it sends is a guess. -/
def OwnGuessOk (side : Side) (t : Trace) (k : Nat) : Prop :=
  ∀ w ko, ownWindow t k = some w → ownKexinit t k = some ko →
    if ko.firstKexFollows then
      ∀ j m, nextSend t w.1 = some (j, m) →
        isDisconnectMsg m = true ∨ GuessPacketOk side ko.kexAlgs.head? m
    else
      ∀ j m, w.1 < j → j < w.2 → t[j]? = some (Ev.send m) → isKexMethodSpecific (msgNum m) = true →
        ∃ p, ((peerWindow t k).map Prod.fst) = some p ∧ p < j

/- RFC text (verbatim):
RFC 4253 7.1:
           After receiving the SSH_MSG_KEXINIT packet from the other side,
           each party will know whether their guess was right.  If the
           other party's guess was wrong, and this field was TRUE, the
           next packet MUST be silently ignored, and both sides MUST then
           act as determined by the negotiated key exchange method.  If
           the guess was right, key exchange MUST continue using the
           guessed packet.
-/
/-- §7.1: "If the other party's guess was wrong, and this field was TRUE, the
next packet MUST be silently ignored, and both sides MUST then act as
determined by the negotiated key exchange method. If the guess was right, key
exchange MUST continue using the guessed packet." The next packet is the
next message this party receives after the peer's KEXINIT. -/
def PeerGuessOk (side : Side) (t : Trace) (k : Nat) : Prop :=
  ∀ w sq kp cs i m h, peerWindow t k = some w → peerKexinit t k = some (sq, kp) →
    kexPairMsgs side t k = some cs → kp.firstKexFollows = true →
    nextRecv t w.1 = some (i, m, h) →
    (guessWrong rfcCaps cs.1 cs.2 = true → h = Handling.ignored) ∧
    (guessWrong rfcCaps cs.1 cs.2 = false → h ≠ Handling.ignored)

/- RFC text (verbatim):
RFC 4253 7.1:
           After receiving the SSH_MSG_KEXINIT packet from the other side,
           each party will know whether their guess was right.  If the
           other party's guess was wrong, and this field was TRUE, the
           next packet MUST be silently ignored, and both sides MUST then
           act as determined by the negotiated key exchange method.  If
           the guess was right, key exchange MUST continue using the
           guessed packet.
-/
/-- Position i holds the packet that follows a wrong guess. -/
def wrongGuessAt (side : Side) (t : Trace) (i : Nat) : Bool :=
  (List.range t.length).any (fun k =>
    match peerWindow t k, peerKexinit t k, kexPairMsgs side t k with
    | some w, some (_, kp), some (c, s) =>
      kp.firstKexFollows && guessWrong rfcCaps c s && ((nextRecv t w.1).map (·.1) == some i)
    | _, _, _ => false)

/- RFC text (verbatim):
RFC 4253 7.1:
           After receiving the SSH_MSG_KEXINIT packet from the other side,
           each party will know whether their guess was right.  If the
           other party's guess was wrong, and this field was TRUE, the
           next packet MUST be silently ignored, and both sides MUST then
           act as determined by the negotiated key exchange method.  If
           the guess was right, key exchange MUST continue using the
           guessed packet.
-/
/-- Whether the next incoming packet is owed unconditional discard. -/
def wrongGuessPending (side : Side) (t : Trace) : Bool :=
  (List.range t.length).any (fun k =>
    match peerWindow t k, peerKexinit t k, kexPairMsgs side t k with
    | some w, some (_, kp), some (c, s) =>
      kp.firstKexFollows && guessWrong rfcCaps c s && (nextRecv t w.1).isNone
    | _, _, _ => false)

end Ssh
