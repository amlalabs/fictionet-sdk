import SshProtoSpec

/-!
# Strict key exchange: a companion to the protocol spec

Strict KEX is draft-miller-sshm-strict-kex-01, an Internet-Draft, not an RFC.
It closes the Terrapin attack (CVE-2023-48795): an on-path attacker who adds
or removes packets before the first NEWKEYS shifts the sequence numbers the
first keys are used with. OpenSSH 9.6 and later, russh, PuTTY, libssh and
AsyncSSH implement it.

The RFC relation (`SshProtoSpec`, `SshEngineSpec.Connection`) does not
import this file; the engine spec does. With no marker in the first KEXINITs
it is off and changes nothing.

| Draft section | Requirement | Definition |
| --- | --- | --- |
| 3.1 | Enable when the client lists "kex-strict-c" and the server "kex-strict-s", or the client "kex-strict-c-v00@openssh.com" and the server "kex-strict-s-v00@openssh.com"; never for one standard and one pre-standard name | `strictOf` |
| 3.1 | Only the initial KEXINIT of each side counts | `strictOf` is read at the first exchange only (engine spec `firstKexinitRefused`) |
| 3.2 | Terminate the connection on a non-KEX message during the initial exchange | `initialKexMessage` |
| 3.2 | The KEXINIT is the first message received from the peer | engine spec `firstKexinitRefused` |
| 3.3 | Reset the sequence number to zero after each NEWKEYS, sent and received | `restart` |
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

/-- §3.2: the messages permitted during the initial exchange: KEXINIT,
NEWKEYS and the method-specific messages, which RFC 4253 §12 numbers 30 to
49 for every method. DISCONNECT is taken too: it ends the connection, which
is what the draft requires for a message outside the exchange. -/
def initialKexMessage (n : Nat) : Bool :=
  n = 1 || n = 20 || n = 21 || (30 ≤ n && n ≤ 49)

/-- §3.3: "the sequence number ... reset to zero" after each NEWKEYS, in the
direction of that NEWKEYS. -/
def restart : Strict → UInt32 → UInt32
  | .off, sequence => sequence
  | .on, _ => 0

end Ssh
