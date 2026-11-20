import SshProtoSpec

/-!
# Extension negotiation (RFC 8308): a companion to the protocol spec

RFC 8308 adds one message, SSH_MSG_EXT_INFO (7), announced by an indicator
name in the kex_algorithms of each side's first KEXINIT. The protocol spec's
decoder keeps number 7 as `Msg.unrecognized 7 body`; this file states what
that body is. The connection relation (`SshEngineSpec.Connection`) states
where the message may be sent and how it is handled.

| RFC 8308 section | Requirement | Definition |
| --- | --- | --- |
| 2.1 | The indicator in the first KEXINIT's kex_algorithms: "ext-info-s" from a server, "ext-info-c" from a client | `extInfoIndicator`, `offersExtInfo` |
| 2.2 | Having offered the indicator, be prepared to accept EXT_INFO from the peer | relation `ExtInfoRecvAt`, `MustNotProcess`, `unimplementedOwedSeqs` |
| 2.2 | Do not send the indicator of the other role | relation `IndicatorRoleOk` |
| 2.2 | Disconnect when an indicator is negotiated as the key exchange method | `isExtInfoIndicator`; relation `negotiate` |
| 2.3 | byte 7, uint32 nr-extensions, then that many (string name, string value) | `decodeExtInfo`, `encExtInfo` |
| 2.3 | Only a party that received the peer's indicator sends EXT_INFO | relation `ExtInfoSendOk` |
| 2.4 | The client sends it only as the next packet after its first NEWKEYS; the server there, or immediately before USERAUTH_SUCCESS | relation `ExtInfoSendOk`, `ExtInfoRecvAt` |
| 2.5 | Ignore unrecognized extension names and their values, whatever bytes they hold; accept every well-formed message within the packet limit | `decodeExtInfo` reads any value bytes; relation `RefusalJustified` allows no refusal of a well-formed EXT_INFO |
| 4.1 | Numbers 7 (SSH_MSG_EXT_INFO) and 8 (SSH_MSG_NEWCOMPRESS) | `SSH_MSG_EXT_INFO`, `SSH_MSG_NEWCOMPRESS` |

SSH_MSG_NEWCOMPRESS belongs to the "delay-compression" extension of
section 3.2, which is optional and has no rule here; its number is recorded.
-/

namespace Ssh

/-- RFC 8308 §4.1. -/
def SSH_MSG_EXT_INFO : UInt8 := 7
/-- RFC 8308 §4.1. -/
def SSH_MSG_NEWCOMPRESS : UInt8 := 8

/-- §2.1: "When acting as client: "ext-info-c"". -/
def extInfoClient : Bytes := nm "ext-info-c"
/-- §2.1: "When acting as server: "ext-info-s"". -/
def extInfoServer : Bytes := nm "ext-info-s"

/-- §2.1: the indicator name of a role. -/
def extInfoIndicator : Side → Bytes
  | .client => extInfoClient
  | .server => extInfoServer

/-- §2.2: "If "ext-info-c" or "ext-info-s" ends up being negotiated as a key
exchange method, the parties MUST disconnect." -/
def isExtInfoIndicator (n : Bytes) : Bool := n = extInfoClient || n = extInfoServer

/-- §2.1: `side` offers extension negotiation in the KEXINIT `k` (its first):
its kex_algorithms lists the indicator of its role, "at any position in the
name-list". -/
def offersExtInfo (side : Side) (k : KexInit) : Bool :=
  k.kexAlgs.contains (extInfoIndicator side)

/-- §2.3: "repeat the following 2 fields "nr-extensions" times: string
extension-name, string extension-value (binary)". -/
def pExtensions : Nat → Parser (List (Bytes × Bytes))
  | 0 => pure []
  | n + 1 => do
    let key ← pStr
    let value ← pStr
    let rest ← pExtensions n
    pure ((key, value) :: rest)

/-- §2.3: the body of SSH_MSG_EXT_INFO after its number byte: uint32
nr-extensions and exactly that many name and value pairs. §2.5: a value is
any byte string, "including null bytes at any position". -/
def decodeExtInfo (body : Bytes) : Except DecodeError (List (Bytes × Bytes)) :=
  (do
    let n ← pU32
    let exts ← pExtensions n.toNat
    pEnd
    pure exts : Parser (List (Bytes × Bytes))).run' body

/-- §2.3: the body a sender writes for the extensions `exts`. -/
def encExtInfo (exts : List (Bytes × Bytes)) : Bytes :=
  encU32 (UInt32.ofNat exts.length) ++
    (exts.map (fun e => encStr e.1 ++ encStr e.2)).flatten

/-- §2.3, §4.2.1: what a sender may put in EXT_INFO. The count is a uint32
and each field a string (RFC 4251 §5); names "MUST follow the conventions
for names defined in [RFC4250], Section 4.6.1", the name syntax of RFC 4251
§6 (`validAlgName`). -/
def ExtInfoSendValid (exts : List (Bytes × Bytes)) : Prop :=
  exts.length < 2 ^ 32 ∧
    ∀ e ∈ exts, validAlgName e.1 = true ∧ FitsU32 e.1 ∧ FitsU32 e.2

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
