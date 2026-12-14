import SshProtoSpec
import SshProtoSpec.Tail6

/-!
# Extension negotiation (RFC 8308): a companion to the protocol spec

RFC 8308 adds one message, SSH_MSG_EXT_INFO (7), announced by an indicator
name in the kex_algorithms of each side's first KEXINIT. The protocol spec's
decoder keeps number 7 as `Msg.unrecognized 7 body`; this file states what
that body is. The connection relation (`SshConnection`) states
where the message may be sent and how it is handled.

| RFC 8308 section | Requirement | Definition |
| --- | --- | --- |
| 2.1 | The indicator in the first KEXINIT's kex_algorithms: "ext-info-s" from a server, "ext-info-c" from a client | `extInfoIndicator`, `offersExtInfo` |
| 2.2 | Having offered the indicator, be prepared to accept EXT_INFO from the peer | relation `extInfoRecvAt`, `MustNotProcess`, `unimplementedOwedSeqs` |
| 2.2 | Do not send the indicator of the other role | relation `IndicatorRoleOk` |
| 2.2 | Disconnect when an indicator is negotiated as the key exchange method | `isExtInfoIndicator`; relation `negotiate` |
| 2.3 | byte 7, uint32 nr-extensions, then that many (string name, string value) | `decodeExtInfo`, `encExtInfo` |
| 2.3 | Only a party that received the peer's indicator sends EXT_INFO | relation `ExtInfoSendOk` |
| 2.4 | The client sends it only as the next packet after its first NEWKEYS; the server there, or immediately before USERAUTH_SUCCESS | relation `ExtInfoSendOk`, `extInfoRecvAt` |
| 2.5 | Ignore unrecognized extension names and their values, whatever bytes they hold; accept every well-formed message within the packet limit | `decodeExtInfo` reads any value bytes; relation `RefusalJustified` allows no refusal of a well-formed EXT_INFO |
| 3.1 | "In this extension, a server MUST enumerate all public key algorithms it might accept during user authentication." | `serverSigAlgs`; relation `ServerSigAlgsOk` |
| 3.1 | "Servers that implement public key authentication SHOULD implement this extension." | `SshRecommended`: `ServerSigAlgsSentOk` |
| 4.1 | Numbers 7 (SSH_MSG_EXT_INFO) and 8 (SSH_MSG_NEWCOMPRESS) | `SSH_MSG_EXT_INFO`, `SSH_MSG_NEWCOMPRESS` |

SSH_MSG_NEWCOMPRESS belongs to the "delay-compression" extension of
section 3.2, which is optional and has no rule here; its number is recorded.
-/

namespace Ssh

/- RFC text (verbatim):
RFC 8308 4.1:
     Value    Message ID             Reference
     -----------------------------------------
     7        SSH_MSG_EXT_INFO       RFC 8308
     8        SSH_MSG_NEWCOMPRESS    RFC 8308
-/
/-- RFC 8308 §4.1. -/
def SSH_MSG_EXT_INFO : UInt8 := 7
/-- RFC 8308 §4.1. -/
def SSH_MSG_NEWCOMPRESS : UInt8 := 8

/- RFC text (verbatim):
RFC 8308 2.1:
     Applications implementing this mechanism MUST add one of the
     following indicator names to the field kex_algorithms in the
     SSH_MSG_KEXINIT message sent by the application in the first key
     exchange:

     o  When acting as server: "ext-info-s"

     o  When acting as client: "ext-info-c"

RFC 8308 2.1:
     The indicator name is added without quotes and MAY be added at any
     position in the name-list, subject to proper separation from other
     names as per name-list conventions.
-/
/-- §2.1: "When acting as client: "ext-info-c"". -/
def extInfoClient : Bytes := nm "ext-info-c"
/-- §2.1: "When acting as server: "ext-info-s"". -/
def extInfoServer : Bytes := nm "ext-info-s"

/-- §2.1: the indicator name of a role. -/
def extInfoIndicator : Side → Bytes
  | .client => extInfoClient
  | .server => extInfoServer

/- RFC text (verbatim):
RFC 8308 2.2:
     Implementations MUST NOT send an incorrect indicator name for their
     role.  Implementations MAY disconnect if the counterparty sends an
     incorrect indicator.  If "ext-info-c" or "ext-info-s" ends up being
     negotiated as a key exchange method, the parties MUST disconnect.
-/
/-- §2.2: "If "ext-info-c" or "ext-info-s" ends up being negotiated as a key
exchange method, the parties MUST disconnect." -/
def isExtInfoIndicator (n : Bytes) : Bool := n = extInfoClient || n = extInfoServer

/- RFC text (verbatim):
RFC 8308 2.1:
     The indicator name is added without quotes and MAY be added at any
     position in the name-list, subject to proper separation from other
     names as per name-list conventions.

RFC 8308 2.2:
     If a client or server offers "ext-info-c" or "ext-info-s"
     respectively, it MUST be prepared to accept an SSH_MSG_EXT_INFO
     message from the peer.
-/
/-- §2.1: `side` offers extension negotiation in the KEXINIT `k` (its first):
its kex_algorithms lists the indicator of its role, "at any position in the
name-list". -/
def offersExtInfo (side : Side) (k : KexInit) : Bool :=
  k.kexAlgs.contains (extInfoIndicator side)

/- RFC text (verbatim):
RFC 8308 2.3:
     A party that received the "ext-info-c" or "ext-info-s" indicator MAY
     send the following message:

       byte       SSH_MSG_EXT_INFO (value 7)
       uint32     nr-extensions
       repeat the following 2 fields "nr-extensions" times:
         string   extension-name
         string   extension-value (binary)

RFC 8308 2.5:
     Extension-value fields are interpreted as defined by their respective
     extension.  This field MAY be empty if permitted by the extension.
     Applications that do not implement or recognize an extension MUST
     ignore its extension-value, regardless of its size or content.
     Applications MUST tolerate any sequence of bytes -- including null
     bytes at any position -- in an unknown extension's extension-value.

RFC 8308 2.5:
     The cumulative size of an SSH_MSG_EXT_INFO message is limited only by
     the maximum packet length that an implementation may apply in
     accordance with [RFC4253].  Implementations MUST accept well-formed
     SSH_MSG_EXT_INFO messages up to the maximum packet length they
     accept.
-/
/-- §2.3: "repeat the following 2 fields "nr-extensions" times: string
extension-name, string extension-value (binary)". -/
def pExtensions : Nat → Parser (List (Bytes × Bytes))
  | 0 => pure []
  | n + 1 => do
    let key ← pStr
    let value ← pStr
    let rest ← pExtensions n
    pure ((key, value) :: rest)

/- RFC text (verbatim): the RFC 8308 2.3 and 2.5 paragraphs above
`pExtensions`. -/
/-- §2.3: the body of SSH_MSG_EXT_INFO after its number byte: uint32
nr-extensions and exactly that many name and value pairs. §2.5: a value is
any byte string, "including null bytes at any position". -/
def decodeExtInfo (body : Bytes) : Except DecodeError (List (Bytes × Bytes)) :=
  (do
    let n ← pU32
    let exts ← pExtensions n.toNat
    pEnd
    pure exts : Parser (List (Bytes × Bytes))).run' body

/- RFC text (verbatim): the RFC 8308 2.3 message format above `pExtensions`. -/
/-- §2.3: the body a sender writes for the extensions `exts`. -/
def encExtInfo (exts : List (Bytes × Bytes)) : Bytes :=
  encU32 (UInt32.ofNat exts.length) ++
    (exts.map (fun e => encStr e.1 ++ encStr e.2)).flatten

/- RFC text (verbatim):
RFC 8308 4.2.1:
     Names in the "Extension Names" registry MUST follow the conventions
     for names defined in [RFC4250], Section 4.6.1.

RFC 4251 6:
     In this protocol, all algorithm and method identifiers MUST be
     printable US-ASCII, non-empty strings no longer than 64 characters.
     Names MUST be case-sensitive.
-/
/-- §2.3, §4.2.1: what a sender may put in EXT_INFO. The count is a uint32
and each field a string (RFC 4251 §5); names (RFC 8308 §4.2.1) "MUST follow the
conventions for names defined in [RFC4250], Section 4.6.1", the name syntax of RFC 4251
§6 (`validAlgName`). -/
def ExtInfoSendValid (exts : List (Bytes × Bytes)) : Prop :=
  exts.length < 2 ^ 32 ∧
    ∀ e ∈ exts, validAlgName e.1 = true ∧ FitsU32 e.1 ∧ FitsU32 e.2

/- RFC text (verbatim):
RFC 8308 3.1:
   This extension is sent with the following extension name and value:

     string      "server-sig-algs"
     name-list   public-key-algorithms-accepted

   The name-list type is a strict subset of the string type and is thus
   permissible as an extension-value.
-/
/-- RFC 8308 §3.1: the extension name "server-sig-algs". -/
def serverSigAlgs : Bytes := nm "server-sig-algs"

/- States no RFC rule: checks of `decodeExtInfo` and `encExtInfo`. -/
/-- §3.1: the "server-sig-algs" extension carries a name-list as its value;
the message with that one extension decodes to it, null bytes in a value
are kept, and a count beyond the fields present is rejected. -/
example : decodeExtInfo (encExtInfo [(nm "server-sig-algs", nm "ssh-ed25519,rsa-sha2-256")]) =
    .ok [(nm "server-sig-algs", nm "ssh-ed25519,rsa-sha2-256")] := by rfl
example : decodeExtInfo (encExtInfo [(nm "x@example.com", [0, 0, 255])]) =
    .ok [(nm "x@example.com", [0, 0, 255])] := by rfl
example : decodeExtInfo [0, 0, 0, 1] = .error .truncated ∧
    decodeExtInfo [0, 0, 0, 0, 9] = .error .trailing := ⟨rfl, rfl⟩

end Ssh
