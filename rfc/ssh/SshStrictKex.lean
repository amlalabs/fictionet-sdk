import SshProtoSpec
import SshProtoSpec.Tail6

/-!
# Strict key exchange: a companion to the protocol spec

Strict KEX is draft-miller-sshm-strict-kex-01, an Internet-Draft, not an RFC.
It closes the Terrapin attack (CVE-2023-48795): an on-path attacker who adds
or removes packets before the first NEWKEYS shifts the sequence numbers the
first keys are used with. OpenSSH 9.6 and later, russh, PuTTY, libssh and
AsyncSSH implement it.

The connection relation (`SshConnection`) imports this file. Strict KEX is on for a connection exactly when the first
KEXINITs carry the markers (`strictOf`). With no marker it is off, and every
rule of the relation is the rule of RFC 4253 unchanged.

| Draft section | Requirement | Definition |
| --- | --- | --- |
| 3.1 | Enable when the client lists "kex-strict-c" and the server "kex-strict-s", or the client "kex-strict-c-v00@openssh.com" and the server "kex-strict-s-v00@openssh.com"; never for one standard and one pre-standard name | `strictOf` |
| 3.1 | Only the initial KEXINIT of each side counts | `strictOf` is read from the first KEXINITs only (relation `strictAt`) |
| 3.2 | Terminate the connection on a non-KEX message during the initial exchange | `initialKexNumber`; relation `StrictViolation`, `strictKexObligation` |
| 3.2 | The KEXINIT is the first message received from the peer | relation `StrictViolation` |
| 3.2 | The sequence number does not wrap before the initial exchange completes | relation `StrictViolation`, `StrictSendOk` |
| 3.2 | A message permitted during the exchange is accepted only the expected number of times | relation `StrictViolation` |
| 3.3 | Reset the sequence number to zero after each NEWKEYS, sent and received | `restart`; relation `seqAt`, `recvSeqNo` |
-/

namespace Ssh

/- RFC text (verbatim):
strict-kex-01 3.1:
     If the client advertises support for the "kex-strict-c" extension and
     the server advertises support for the "kex-strict-s" extension, then
     both endpoints MUST enable the transport protocol changes described
     below for the duration of the connection.
-/
/-- §3.1: whether strict KEX is on for the connection. -/
inductive Strict where
  | off
  | on
  deriving DecidableEq, Repr

/- RFC text (verbatim):
strict-kex-01 3.1:
     Specifically, a client indicates support for this extension by
     including either the standard "kex-strict-c" identifier and/or the
     pre-standard "kex-strict-c-v00@openssh.com" identifier in the
     kex_algorithms field of the initial SSH_MSG_KEXINIT packet.

strict-kex-01 3.1:
     Similarly, a server indicates support by including either the
     standard "kex-strict-s" identifier and/or the pre-standard "kex-
     strict-s-v00@openssh.com" identifier in its kex_algorithms field.
-/
/-- §3.1: "kex-strict-c", the standard client marker. -/
def strictClient : Bytes := nm "kex-strict-c"
/-- §3.1: "kex-strict-s", the standard server marker. -/
def strictServer : Bytes := nm "kex-strict-s"
/-- §3.1: "kex-strict-c-v00@openssh.com", the pre-standard client marker. -/
def strictClientV00 : Bytes := nm "kex-strict-c-v00@openssh.com"
/-- §3.1: "kex-strict-s-v00@openssh.com", the pre-standard server marker. -/
def strictServerV00 : Bytes := nm "kex-strict-s-v00@openssh.com"

/- RFC text (verbatim):
strict-kex-01 3.1:
     If the client advertises support for the "kex-strict-c" extension and
     the server advertises support for the "kex-strict-s" extension, then
     both endpoints MUST enable the transport protocol changes described
     below for the duration of the connection.

strict-kex-01 3.1:
     Similarly, if the client offers support for the pre-standard
     extension name "kex-strict-c-v00@openssh.com" and the server
     advertises "kex-strict-s-v00@openssh.com" then both ends MUST enable
     the protocol changes below.

strict-kex-01 3.1:
     SSH implementations MUST NOT enable Strict KEX if one offers only the
     standard name (i.e. "kex-strict-[cs]") and the other offers only the
     pre-standard name ("kex-strict-[cs]-v00@openssh.com").

strict-kex-01 3.1:
     Finally, the "kex-strict-*" pseudo-algorithm identifiers are valid
     only in the initial SSH_MSG_KEXINIT message from each endpoint.
     Their presence or absence in subsequent SSH_MSG_KEXINIT packets MUST
     be ignored by all parties.
-/
/-- Over the kex_algorithms lists of the client's and the server's initial
KEXINIT (the relation's `strictAt` reads only the first KEXINITs): on when
both list the standard names, or both the pre-standard names; otherwise off,
which covers one side offering only the standard name and the other only the
pre-standard one. -/
def strictOf (client server : List Bytes) : Strict :=
  if client.contains strictClient && server.contains strictServer then .on
  else if client.contains strictClientV00 && server.contains strictServerV00 then .on
  else .off

/- RFC text (verbatim):
strict-kex-01 3.2:
     When strict KEX is enabled, implementations MUST terminate the
     connection if they receive a non-KEX message during the initial key
     exchange.  Permitted messages include only SSH_MSG_KEXINIT,
     SSH_MSG_NEWKEYS and the messages specific to each KEX algorithm:

     *  SSH_MSG_KEXDH_INIT and SSH_MSG_KEXDH_REPLY for the modp-DH diffie-
        hellman-* algorithms (Section 8 of [RFC4253]).

     *  SSH_MSG_KEX_DH_GEX_REQUEST_OLD, SSH_MSG_KEX_DH_GEX_REQUEST,
        SSH_MSG_KEX_DH_GEX_GROUP, SSH_MSG_KEX_DH_GEX_INIT and
        SSH_MSG_KEX_DH_GEX_REPLY for the Diffie Hellman group exchange
        diffie-hellman-group-exchange-* algorithms (Section 5 of
        [RFC4419]).

     *  SSH_MSG_KEX_ECDH_INIT and SSH_MSG_KEX_ECDH_REPLY for ECDH KEX
        algorithms defined in (Section 7.1 of [RFC5656]) and the hybrid
        Streamlined NTRUPrime/X25519 post-quantum KEM
        ([I-D.ietf-sshm-ntruprime-ssh]).

     *  SSH_MSG_KEX_HYBRID_INIT and SSH_MSG_KEX_HYBRID_REPLY for the
        hybrid ML-KEM/ECDH algorithms ([I-D.ietf-sshm-mlkem-hybrid-kex]).
-/
/-- The numbers a party may receive from `sender` during the initial
exchange of a modp-DH "diffie-hellman-*" method or an ECDH method (RFC 5656
§7.1): KEXINIT (20), NEWKEYS (21), and the message that role sends,
KEXDH_INIT / KEX_ECDH_INIT (30) from the client and KEXDH_REPLY /
KEX_ECDH_REPLY (31) from the server. Group exchange is `initialGexNumber`.
The hybrid methods of the list are drafts and not defined in this package;
the relation's `strictPermitted` takes their numbers 30 to 49. -/
def initialKexNumber (sender : Side) (n : Nat) : Bool :=
  n = 20 || n = 21 ||
    match sender with
    | .client => n = 30
    | .server => n = 31

/- RFC text (verbatim):
strict-kex-01 3.2:
     When strict KEX is enabled, implementations MUST terminate the
     connection if they receive a non-KEX message during the initial key
     exchange.  Permitted messages include only SSH_MSG_KEXINIT,
     SSH_MSG_NEWKEYS and the messages specific to each KEX algorithm:

strict-kex-01 3.2:
     *  SSH_MSG_KEX_DH_GEX_REQUEST_OLD, SSH_MSG_KEX_DH_GEX_REQUEST,
        SSH_MSG_KEX_DH_GEX_GROUP, SSH_MSG_KEX_DH_GEX_INIT and
        SSH_MSG_KEX_DH_GEX_REPLY for the Diffie Hellman group exchange
        diffie-hellman-group-exchange-* algorithms (Section 5 of
        [RFC4419]).

RFC 4419 5:
       #define SSH_MSG_KEX_DH_GEX_REQUEST_OLD  30
       #define SSH_MSG_KEX_DH_GEX_REQUEST      34
       #define SSH_MSG_KEX_DH_GEX_GROUP        31
       #define SSH_MSG_KEX_DH_GEX_INIT         32
       #define SSH_MSG_KEX_DH_GEX_REPLY        33
-/
/-- The numbers a party may receive from `sender` during the initial
exchange of a group exchange method: KEXINIT (20), NEWKEYS (21), and the
messages of that role: REQUEST_OLD (30), REQUEST (34) and INIT (32) from the
client, GROUP (31) and REPLY (33) from the server. -/
def initialGexNumber (sender : Side) (n : Nat) : Bool :=
  n = 20 || n = 21 ||
    match sender with
    | .client => n = 30 || n = 32 || n = 34
    | .server => n = 31 || n = 33

/-- The two request numbers, 30 and 34: a client sends one request, so the two
together are more than "the expected number of times" (§3.2). -/
def gexRequestNumber (n : Nat) : Bool := n = 30 || n = 34

/- RFC text (verbatim):
strict-kex-01 3.2:
     When strict KEX is enabled, implementations MUST terminate the
     connection if they receive a non-KEX message during the initial key
     exchange.  Permitted messages include only SSH_MSG_KEXINIT,
     SSH_MSG_NEWKEYS and the messages specific to each KEX algorithm:
-/
/-- At a receiver of `sender`'s packets, for a DH method. DISCONNECT (1) is
not judged: receiving it ends the connection, which is what the draft
requires for a message outside the exchange. -/
def initialKexMessage (sender : Side) (n : Nat) : Bool :=
  n = 1 || initialKexNumber sender n

/- RFC text (verbatim):
strict-kex-01 3.3:
     When strict KEX is enabled, both the client and server MUST reset
     their sequence numbers at the conclusion of the initial KEX and for
     each subsequent KEX.  The sequence point for this reset is after
     SSH_MSG_NEWKEYS.

strict-kex-01 3.3:
     Specifically, the sequence number used when sending packets MUST be
     reset to zero immediately after any SSH_MSG_NEWKEYS packet is sent.

strict-kex-01 3.3:
     Likewise, the expected sequence number for packets received from the
     peer MUST be reset after a SSH_MSG_NEWKEYS is received.
-/
/-- The sequence number after a NEWKEYS in its direction. -/
def restart : Strict → UInt32 → UInt32
  | .off, sequence => sequence
  | .on, _ => 0

/- States no RFC rule: checks of `initialKexMessage`. -/
/-- IGNORE, DEBUG and every number 32 to 49 are refused in a DH exchange; the
server's own reply number is refused from a client. -/
example : initialKexMessage .client 2 = false ∧ initialKexMessage .client 4 = false ∧
    initialKexMessage .client 31 = false ∧ initialKexMessage .client 40 = false ∧
    initialKexMessage .client 30 = true ∧ initialKexMessage .server 31 = true ∧
    initialKexMessage .server 30 = false := by decide

end Ssh
