import SshProtoSpec

/-!
# Strict key exchange: a companion to the protocol spec

Strict KEX is draft-miller-sshm-strict-kex-01, an Internet-Draft, not an RFC.
It closes the Terrapin attack (CVE-2023-48795): an on-path attacker who adds
or removes packets before the first NEWKEYS shifts the sequence numbers the
first keys are used with. OpenSSH 9.6 and later, russh, PuTTY, libssh and
AsyncSSH implement it.

The connection relation (`SshEngineSpec.Connection`) and the engine spec both
import this file. Strict KEX is on for a connection exactly when the first
KEXINITs carry the markers (`strictOf`). With no marker it is off, and every
rule of the relation is the rule of RFC 4253 unchanged.

| Draft section | Requirement | Definition |
| --- | --- | --- |
| 3.1 | Enable when the client lists "kex-strict-c" and the server "kex-strict-s", or the client "kex-strict-c-v00@openssh.com" and the server "kex-strict-s-v00@openssh.com"; never for one standard and one pre-standard name | `strictOf` |
| 3.1 | Only the initial KEXINIT of each side counts | `strictOf` is read from the first KEXINITs only (relation `strictAt`, engine spec `firstKexinitRefused`) |
| 3.2 | Terminate the connection on a non-KEX message during the initial exchange | `initialKexNumber`; relation `StrictViolation`, `strictKexObligation`; engine spec `strictRefuses` |
| 3.2 | The KEXINIT is the first message received from the peer | relation `StrictViolation`; engine spec `firstKexinitRefused` |
| 3.2 | The sequence number does not wrap before the initial exchange completes | relation `StrictViolation`, `StrictSendOk` |
| 3.2 | A message permitted during the exchange is accepted only the expected number of times | relation `StrictViolation` |
| 3.3 | Reset the sequence number to zero after each NEWKEYS, sent and received | `restart`; relation `seqAt`, `recvSeqNo` |
-/

namespace Ssh

/-- §3.1: whether strict KEX is on for the connection. -/
inductive Strict where
  | off
  | on
  deriving DecidableEq, Repr

/-- §3.1: "kex-strict-c", the standard client marker. -/
def strictClient : Bytes := nm "kex-strict-c"
/-- §3.1: "kex-strict-s", the standard server marker. -/
def strictServer : Bytes := nm "kex-strict-s"
/-- §3.1: "kex-strict-c-v00@openssh.com", the pre-standard client marker. -/
def strictClientV00 : Bytes := nm "kex-strict-c-v00@openssh.com"
/-- §3.1: "kex-strict-s-v00@openssh.com", the pre-standard server marker. -/
def strictServerV00 : Bytes := nm "kex-strict-s-v00@openssh.com"

/-- §3.1, of the kex_algorithms lists of the client's and the server's
initial KEXINIT: "If the client advertises support for the "kex-strict-c"
extension and the server advertises support for the "kex-strict-s"
extension, then both endpoints MUST enable the transport protocol changes";
the same for the pre-standard names; "SSH implementations MUST NOT enable
Strict KEX if one offers only the standard name ... and the other offers
only the pre-standard name". -/
def strictOf (client server : List Bytes) : Strict :=
  if client.contains strictClient && server.contains strictServer then .on
  else if client.contains strictClientV00 && server.contains strictServerV00 then .on
  else .off

/-- §3.2: "Permitted messages include only SSH_MSG_KEXINIT, SSH_MSG_NEWKEYS
and the messages specific to each KEX algorithm: SSH_MSG_KEXDH_INIT and
SSH_MSG_KEXDH_REPLY for the modp-DH diffie-hellman-* algorithms (Section 8
of [RFC4253])". The numbers a party may receive from `sender` during the
initial exchange of a DH method: KEXINIT (20), NEWKEYS (21), and the DH
message that role sends, KEXDH_INIT (30) from the client and KEXDH_REPLY
(31) from the server. -/
def initialKexNumber (sender : Side) (n : Nat) : Bool :=
  n = 20 || n = 21 ||
    match sender with
    | .client => n = 30
    | .server => n = 31

/-- §3.2 at a receiver of `sender`'s packets, for a DH method.
DISCONNECT (1) is taken too: it ends the connection, which is what the draft
requires for a message outside the exchange. -/
def initialKexMessage (sender : Side) (n : Nat) : Bool :=
  n = 1 || initialKexNumber sender n

/-- §3.3: "the sequence number ... reset to zero" after each NEWKEYS, in the
direction of that NEWKEYS. -/
def restart : Strict → UInt32 → UInt32
  | .off, sequence => sequence
  | .on, _ => 0

/-- IGNORE, DEBUG and every number 32 to 49 are refused in a DH exchange; the
server's own reply number is refused from a client. -/
example : initialKexMessage .client 2 = false ∧ initialKexMessage .client 4 = false ∧
    initialKexMessage .client 31 = false ∧ initialKexMessage .client 40 = false ∧
    initialKexMessage .client 30 = true ∧ initialKexMessage .server 31 = true ∧
    initialKexMessage .server 30 = false := by decide

end Ssh
