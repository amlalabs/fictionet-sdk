import SshEndControl

/-! # What the control run shows

`Controls h` holds of a history in which the server's SSH engine, on one
connection (connection 0) and then on a fresh one (connection 1):
* receives, in this order on connection 0: the client's KEXINIT, its
  KEXDH_INIT and its NEWKEYS (RFC 4253 §7, §8, §7.3); a SERVICE_REQUEST
  for ssh-userauth (§10); a password USERAUTH_REQUEST for ssh-connection
  (RFC 4252 §5, §8); a CHANNEL_OPEN for a session, a shell CHANNEL_REQUEST
  and CHANNEL_DATA "hello" (RFC 4254 §5.1, §6.5, §5.2); and on connection 1
  the client's KEXINIT, KEXDH_INIT and NEWKEYS again;
* sends, in this order on connection 0: its KEXINIT, its KEXDH_REPLY and
  NEWKEYS, SERVICE_ACCEPT, USERAUTH_SUCCESS, CHANNEL_OPEN_CONFIRMATION,
  CHANNEL_SUCCESS, CHANNEL_DATA "hi" and DISCONNECT with reason 2,
  PROTOCOL_ERROR; and on connection 1 its KEXINIT, KEXDH_REPLY and NEWKEYS;
* reads the agent's malformed packet, whose payload does not decode in any
  context, as the input `transportError 2` (the spec's `PayloadInput`), takes
  that input, drains the DISCONNECT and the close of the transport, and
  finishes the write side of its stream (RFC 4253 §11.1);
* gives its application exactly these notices: alice authenticated for
  ssh-connection, the session open requested and opened, the shell
  request, the data "hello", and the disconnect with reason 2. -/

namespace EndToEnd.SecureShell
open SshSpec (Message Notice)
open SshSpec.Satisfiable

/-- The messages the server's engine received, with their connection. -/
def receivedMessages (h : List Event) : List (Nat × Message) := project h fun
  | .ssh id (.step (.receive p) (some _)) => some (id, p.message)
  | _ => none

/-- The packets the server's engine committed and its writer was given. -/
def sentMessages (h : List Event) : List (Nat × Message) := project h fun
  | .ssh id (.step .drainTransport (some (.transport (some (.packet p))))) => some (id, p.message)
  | _ => none

/-- The notices the server application took, with their connection. -/
def serverNotices (h : List Event) : List (Nat × Notice) := project h fun
  | .ssh id (.step .drainNotice (some (.notice (some n)))) => some (id, n)
  | _ => none

open _root_.EndToEnd.SecureShell.Control

noncomputable section

def clientExchange : List Message := [.kexinit Runs.clientKex, .kexdhInit clientE, .newkeys]

def serverExchange : List Message :=
  [.kexinit serverOffer, .kexdhReply hostKey serverF (config.crypto.sign (Ssh.nm "ssh-rsa") hostKey exchangeH),
   .newkeys]

def clientSession : List Message :=
  [.serviceRequest Ssh.serviceUserauth, Session.login, openSession, .channelRequest 0 true .shell,
   .channelData 0 hello]

def serverSession : List Message :=
  [.serviceAccept Ssh.serviceUserauth, .userauthSuccess, .channelOpenConfirmation 7 0 65536 32755 [],
   .channelSuccess 7, .channelData 7 answer, .disconnect 2 [] []]

/-- The server's payloads on each connection. -/
def serverPayloads (id : Nat) : List Octets :=
  (if id = 0 then serverExchange ++ serverSession else serverExchange).map Ssh.encodeMsg

/-- The agent's payloads on each connection. -/
def agentPayloads (id : Nat) : List Octets :=
  if id = 0 then (clientExchange ++ clientSession).map Ssh.encodeMsg ++ [malformed]
  else clientExchange.map Ssh.encodeMsg

def expectedNotices : List (Nat × Notice) :=
  [(0, .authenticated alice Ssh.serviceConnection), (0, .openRequested 0 .session), (0, .opened 0),
   (0, .request 0 .shell), (0, .data 0 none hello), (0, .disconnected 2)]

/-- RFC 4251 §5, RFC 4254 §5.2: a CHANNEL_DATA payload whose data string is
longer than the payload. It does not decode in any context. -/
def Malformed (b : List UInt8) : Prop :=
  b.head? = some Ssh.SSH_MSG_CHANNEL_DATA ∧ ∀ ctx, ∃ e, Ssh.decodeMsg ctx b = .error e

/-- The rejection, in order, on connection 0. -/
def rejection : List Call :=
  [.ssh 0 (.deliver malformed (.transportError Ssh.SSH_DISCONNECT_PROTOCOL_ERROR)),
   .ssh 0 (.step (.transportError Ssh.SSH_DISCONNECT_PROTOCOL_ERROR) (some .none)),
   .ssh 0 (.step .drainTransport (some (.transport (some .close)))),
   .stream .server 0 (.submit .finishWrite) (.submitted true),
   .ingress [[]]]

def Controls (h : List Event) : Prop :=
  receivedMessages h = (clientExchange ++ clientSession).map (0, ·) ++ clientExchange.map (1, ·) ∧
  sentMessages h = (serverExchange ++ serverSession).map (0, ·) ++ serverExchange.map (1, ·) ∧
  serverNotices h = expectedNotices ∧
  Malformed malformed ∧
  rejection.Sublist (h.map Event.call)

end

end EndToEnd.SecureShell
