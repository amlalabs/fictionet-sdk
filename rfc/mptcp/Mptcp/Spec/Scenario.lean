import Mptcp.Spec.Reactions

section

set_option autoImplicit false

/-!
# One MPTCP connection that meets the rules at once

A connection between host A (the initiator) and host B, with values chosen
once and used by every rule: the first subflow's MP_CAPABLE handshake
(version 1, HMAC-SHA256, no checksums), A's first data with the MP_CAPABLE
data parameters, B's Data ACK, a second subflow joined with MP_JOIN and its
HMACs, B's ADD_ADDR with its HMAC and A's echo, a DATA_FIN that closes the
connection, and the TCP checks, windows and buffers on the way. Every
statement below is a rule of `MptcpProtocolRules` (or of the wire
specification) instantiated with this connection's values, and the
connection does the work: it negotiates, sends and maps data, acknowledges
it, joins a subflow, advertises an address and closes. The theorems
`handshake`, `dataTransfer`, `join`, `address`, `close`, `fastClose` (the
other way to end the connection), `tcpChecks` and `moreRules` state the
rules for these values; `mptcp_satisfiable` collects the rules that make a
host act in each part. The rules a host meets by reacting to a failure
(fallback, MP_FAIL, checksum failures, missing mappings) are in
`MptcpReactions`, each with a reaction for every input.

The keys, tokens, IDSNs and HMACs are those of RFC 8684 §3.1 and §3.2
(`token`, `idsn`, `joinSynAckHmac`, `joinAckHmac`, `addAddrHmac`), kept as
expressions: every rule compares them with the same expression, so no hash
is evaluated.
-/

namespace MptcpSpec.Scenario

open MptcpSpec MptcpSpec.Reactions

set_option maxRecDepth 100000

def keyA : UInt64 := 0x0102030405060708
def keyB : UInt64 := 0x1112131415161718

/-- Both hosts: version 1, HMAC-SHA256, no checksums required (the
administrator's choice, §3.1), but checksums accepted if the peer asks. -/
def policy : HostPolicy := ⟨[1], fun _ => 1, true, true⟩

def fl : FlagsV1 := { checksumRequired := false, crypto := 1 }

def syn : Capable := .synV1 1 fl
def synAck : Capable := .synAckV1 fl keyB
def ack : Capable := .ackV1 fl keyA keyB

/-! ## A's first data and B's Data ACK (§3.1, §3.3) -/

/-- A's first data: two octets at subflow sequence number 1. -/
def seg1 : SegmentView := ⟨⟨false, true, false⟩, 1, [0x41, 0x42]⟩

/-- The MP_CAPABLE with data parameters that carries the first data. -/
def firstData : Capable := .ackDataV1 fl keyA keyB 2 none

/-- The mapping the data parameters declare: DSN IDSN-A + 1, SSN 1, two
octets. -/
def m1 : Mapping := ⟨.long (idsn keyA + 1), 1, 2, none⟩

def d1 : Declared := Declared.ofMapping (idsn keyA + 1) m1 false 1

/-- B's Data ACK for the two octets: the DSN after them. -/
def dataAck1 : MptcpOption := .dss { dataAck := some (.long (dsnAt (idsn keyA) 3)) }

/-! ## A second subflow (§3.2) -/

def addrA1 : IpAddr := .v4 [192, 0, 2, 1]
def addrA2 : IpAddr := .v4 [192, 0, 2, 11]
def addrB1 : IpAddr := .v4 [198, 51, 100, 1]
def addrB2 : IpAddr := .v4 [198, 51, 100, 2]

def jk : JoinKeys := ⟨keyA, keyB⟩
def nonceA : UInt32 := 7
def nonceB : UInt32 := 9

/-- A's SYN from its second address, Address ID 1, with B's token. -/
def joinSynO : MptcpOption := .joinSyn false 1 (token keyB) nonceA
/-- B's SYN/ACK from its first address (Address ID 0) with HMAC-B. -/
def joinSynAckO : MptcpOption := .joinSynAck false 0 (joinSynAckHmac keyB keyA nonceB nonceA) nonceB
/-- A's ACK with HMAC-A. -/
def joinAckO : MptcpOption := .joinAck (joinAckHmac keyA keyB nonceA nonceB)

def knownTokens : List UInt32 := [token keyB]
def keysFor (t : UInt32) : Option JoinKeys := if t = token keyB then some jk else none

def tuple2 : SubflowTuple := ⟨addrB1, addrA2, 443, 40000⟩

/-! ## B advertises its second address (§3.4.1) -/

def addB : AddAddr :=
  { addrId := 3, addr := addrB2, port := none, echo := false,
    truncHmac := some (addAddrHmac keyB keyA 3 addrB2 none) }

/-- What A received from B's addresses, accepted: the SYN/ACK and the
ADD_ADDR. -/
def receivedByA : List (IpAddr × Bool × MptcpOption) :=
  [(addrB1, true, joinSynAckO), (addrB1, true, .addAddr addB)]

/-! ## The DATA_FIN and the end of the connection (§3.3.3) -/

/-- A's DATA_FIN after its two octets: offset 3, not attached to data. -/
def finM : Mapping := ⟨.long (dsnAt (idsn keyA) 3), 0, 1, none⟩
def segFin : SegmentView := ⟨⟨false, true, false⟩, 3, []⟩

/-! ## The TCP checks before MPTCP signals are processed (§3) -/

/-- An ESTABLISHED subflow that has sent 100 octets and expects octet 500:
the segment B sends next passes TCP's checks, so its MPTCP options may be
acted on. -/
def view : TcpView := ⟨.synchronized, 1000, 1100, 500, 4096, 4096⟩
def nextSeg : TcpSegment := ⟨⟨false, true, false⟩, 500, 1100, 2⟩

/-! ## The same first data, when a middlebox strips the options (§3.7) -/

/-- The final infinite mapping A sends: from the first data octet (subflow
position 1, DSN IDSN-A + 1) onward. -/
def mInf : Mapping := ⟨.long (idsn keyA + 1), 1, 0, none⟩
def finalInf : MptcpOption := .dss { mapping := some mInf }

/-- A later data segment on the first subflow, without options. -/
def seg2 : SegmentView := ⟨⟨false, true, false⟩, 3, [0x43]⟩

end MptcpSpec.Scenario

end
