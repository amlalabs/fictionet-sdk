import QuicTrace.Diagnose

/-! Version Negotiation and Retry packets of a network capture (RFC 9000
sections 6, 17.2.1 and 17.2.5; RFC 9369 section 4.1). They carry no frames, so
`Conforms` does not see them. tools/quic_to_lean.py supplies their decoded
fields; Lean checks the fields against the wire bytes with `PacketImage` and
checks the sender rules (`VnOk`; `RetryOk`, from `RetrySendOk` and
`InitialAfterRetryOk`). The Retry Integrity
Tag (RFC 9001 section 5.8, `RetryTagValid`) needs AES-GCM; tools/quic_decrypt.py
checks it and the module that holds the capture says so. -/

namespace QuicTrace
open QuicSpec

instance (u : Nat) (d s : Bytes) (vs : List Nat) (bs : Bytes) :
    Decidable (PacketImage 0 (.versionNegotiation u d s vs) bs 0) :=
  inferInstanceAs (Decidable (u < 128 ∧ d.length ≤ 255 ∧ s.length ≤ 255 ∧
    (∀ x ∈ vs, x < 2 ^ 32) ∧ 0 = 0 ∧
    bs = [UInt8.ofNat (0x80 + u)] ++ beBytes 4 0 ++ [UInt8.ofNat d.length] ++ d ++
      [UInt8.ofNat s.length] ++ s ++ vs.flatMap (beBytes 4)))

instance (v : Version) (u : Nat) (d s t g bs : Bytes) :
    Decidable (PacketImage 0 (.retry v u d s t g) bs 0) :=
  inferInstanceAs (Decidable (u < 16 ∧ d.length ≤ 20 ∧ s.length ≤ 20 ∧ g.length = 16 ∧ 0 = 0 ∧
    bs = retryWithoutTag v u d s t ++ g))

instance (bs : Bytes) : Decidable (IsLong bs) := by
  unfold IsLong
  infer_instance

instance (x : Nat) : Decidable (ReservedVersion x) := by
  unfold ReservedVersion
  infer_instance

/-- RFC 9000 17.2: a long header up to its Source Connection ID. -/
def longPrefix (b0 : UInt8) (version : Nat) (dcid scid : Bytes) : Bytes :=
  [b0] ++ beBytes 4 version ++ [UInt8.ofNat dcid.length] ++ dcid ++
    [UInt8.ofNat scid.length] ++ scid

/-- `bs` starts with `pre`. -/
def StartsWith (bs pre : Bytes) : Prop := bs.take pre.length = pre

instance (bs pre : Bytes) : Decidable (StartsWith bs pre) := by
  unfold StartsWith
  infer_instance

/-- A client packet of a version the server does not support and the
server's Version Negotiation packet. `probe` is the client packet's long
header through its Source Connection ID; `probeDatagram` is the size of the
UDP datagram that carried it. -/
structure VnView where
  probe : Bytes
  probeDatagram : Nat
  probeDcid : Bytes
  probeScid : Bytes
  wire : Bytes
  unused : Nat
  dcid : Bytes
  scid : Bytes
  versions : List Nat

/-- RFC 9000 rules for a server's Version Negotiation, for any server. The
spec's `VnSendOk` is the rule for this SDK's engine, which knows versions 1
and 2 only; other servers list other versions they support (Google lists
draft-29), so its version-list clause does not apply to them. The client
packet is a long header of a reserved version (15: never supported) in a
datagram of at least 1200 bytes (5.2.2: "Servers MUST drop smaller
packets"); the Version Negotiation packet decodes to its fields
(`PacketImage`), echoes the client's IDs swapped (17.2.1: "MUST include the
value from the Source Connection ID field ... MUST be copied from the
Destination Connection ID"), and does not list the client's version (6.1:
the server does not support it; 6.2: a client MUST discard a Version
Negotiation packet that lists it). -/
def VnOk (v : VnView) : Prop :=
  StartsWith v.probe (longPrefix (v.probe.headD 0) (longVersion v.probe) v.probeDcid v.probeScid) ∧
  IsLong v.probe ∧ ReservedVersion (longVersion v.probe) ∧
  1200 ≤ v.probeDatagram ∧
  PacketImage 0 (.versionNegotiation v.unused v.dcid v.scid v.versions) v.wire 0 ∧
  v.dcid = v.probeScid ∧ v.scid = v.probeDcid ∧
  longVersion v.probe ∉ v.versions

instance (v : VnView) : Decidable (VnOk v) := by
  unfold VnOk
  infer_instance

/-- A Retry with the client Initial before it and the client Initial after
it. `first` and `next` are the unprotected headers of those Initials (both in
the trace); `nextTokenLen` is the Token Length field of `next`. -/
structure RetryView where
  first : Bytes
  firstDcid : Bytes
  firstScid : Bytes
  wire : Bytes
  unused : Nat
  dcid : Bytes
  scid : Bytes
  token : Bytes
  tag : Bytes
  next : Bytes
  nextTokenLen : Bytes

/-- The long header type of an unprotected header, when it is version 1 or 2. -/
def longType? (header : Bytes) : Option LongType :=
  (Version.ofWire? (longVersion header)).map fun v => LongType.ofBits v (byte0 header / 16 % 4)

/-- `RetrySendOk` without `RetryTagValid` (17.2.5.1, 17.2.5.2, RFC 9369 4.1)
and `InitialAfterRetryOk` without `CryptoMatches` (17.2.5.2, 17.2.5.3, RFC
9369 4.1): the Retry decodes to the fields (`PacketImage`) and keeps the
client Initial's version; its DCID is the client's SCID, its SCID differs
from the client's DCID, its token is not empty; the next client Initial has
the same version, the Retry's SCID as DCID, the same SCID, and the Retry's
token. -/
def RetryOk (r : RetryView) : Prop :=
  match Version.ofWire? (longVersion r.wire) with
  | none => False
  | some v =>
    longType? r.wire = some .retry ∧
    PacketImage 0 (.retry v r.unused r.dcid r.scid r.token r.tag) r.wire 0 ∧
    longType? r.first = some .initial ∧
    StartsWith r.first (longPrefix (r.first.headD 0) v.wire r.firstDcid r.firstScid) ∧
    r.dcid = r.firstScid ∧ r.scid ≠ r.firstDcid ∧ r.token ≠ [] ∧
    longType? r.next = some .initial ∧ VarintEnc r.token.length r.nextTokenLen ∧
    StartsWith r.next
      (longPrefix (r.next.headD 0) v.wire r.scid r.firstScid ++ r.nextTokenLen ++ r.token)

instance (r : RetryView) : Decidable (RetryOk r) := by
  unfold RetryOk
  split <;> infer_instance

/-- The two client Initials are packets of the trace. -/
def RetryInTrace (ps : List PacketView) (r : RetryView) : Prop :=
  (∃ p ∈ ps, p.fromServer = false ∧ p.header = r.first) ∧
  (∃ p ∈ ps, p.fromServer = false ∧ p.header = r.next)

instance (ps : List PacketView) (r : RetryView) : Decidable (RetryInTrace ps r) := by
  unfold RetryInTrace
  infer_instance

end QuicTrace
