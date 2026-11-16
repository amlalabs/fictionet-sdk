import MptcpProtoSpec

/-! Wire values consumed by the v1 endpoint. The decoder also accepts v0
capability forms, so its enclosing option domain remains separate. -/

namespace MptcpEngine
open MptcpSpec

/-- RFC 8684 section 3.3.1: sequence field width remains observable. -/
inductive SeqField where
  | short (n : UInt32)
  | long (n : UInt64)
  deriving DecidableEq, Repr

/-- RFC 8684 sections 3.1 and 3.3: flag values for the specified algorithm. -/
structure FlagsV1 where
  checksumRequired : Bool := true
  noNewSubflowsToSource : Bool := false
  crypto : Nat := 1
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.1: exact handshake option forms. -/
inductive Capable where
  | synV1 (version : Nat) (flags : FlagsV1)
  | synAckV1 (flags : FlagsV1) (key : UInt64)
  | ackV1 (flags : FlagsV1) (sender receiver : UInt64)
  | ackDataV1 (flags : FlagsV1) (sender receiver : UInt64) (length : UInt16)
      (checksum : Option UInt16)
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.3: zero length denotes an infinite mapping. -/
structure Mapping where
  dsn : SeqField
  ssn : UInt32
  dataLevelLength : UInt16
  checksum : Option UInt16
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.3: DATA_FIN is independent of TCP FIN. -/
structure Dss where
  dataAck : Option SeqField := none
  mapping : Option Mapping := none
  dataFin : Bool := false
  deriving DecidableEq, Repr

/-- RFC 8684 sections 3.2 and 3.4: the original tuple remains the API tuple. -/
inductive IpAddr where
  | v4 (octets : Bytes)
  | v6 (octets : Bytes)
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.4.1: the address bytes authenticated by ADD_ADDR. -/
def IpAddr.bytes : IpAddr → Bytes
  | .v4 bytes => bytes
  | .v6 bytes => bytes

/-- RFC 8684 sections 3.2 and 3.4.1: an address and TCP port. -/
structure Endpoint where
  address : IpAddr
  port : UInt16
  deriving DecidableEq, Repr

/-- RFC 8684 sections 3.2 and 4: the TCP endpoint pair identifies a subflow. -/
structure Tuple where
  localEnd : Endpoint
  remoteEnd : Endpoint
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.4.1: the echo has no HMAC. -/
structure AddAddr where
  addrId : UInt8
  addr : IpAddr
  port : Option UInt16
  echo : Bool := false
  truncHmac : Option UInt64 := none
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.4.1: absent port is two zero octets in the HMAC. -/
def addressMac (own peer : UInt64) (a : AddAddr) : UInt64 :=
  u64 ((hmacSha256 (be64 own ++ be64 peer)
    ([a.addrId] ++ a.addr.bytes ++ be16 (a.port.getD 0))).drop 24)

/-- RFC 8684 sections 3.5 to 3.7: reset reasons are the assigned wire codes. -/
inductive TcpRstReason where
  | unspecified | mptcpSpecific | lackOfResources | adminProhibited
  | tooMuchOutstandingData | unacceptablePerformance | middleboxInterference
  | other (code : UInt8)
  deriving DecidableEq, Repr

/-- RFC 8684 section 3: decoded option shapes, including ignored extensions. -/
inductive MptcpOption where
  | capable (value : Capable)
  | joinSyn (backup : Bool) (id : UInt8) (receiverToken nonce : UInt32)
  | joinSynAck (backup : Bool) (id : UInt8) (mac : UInt64) (nonce : UInt32)
  | joinAck (mac : Bytes)
  | dss (value : Dss)
  | addAddr (value : AddAddr)
  | removeAddr (ids : List UInt8)
  | prio (backup : Bool)
  | fail (dsn : UInt64)
  | fastClose (receiverKey : UInt64)
  | tcpRst (transient : Bool) (reason : TcpRstReason)
  | experimental (lowNibble : Nat) (payload : Bytes)
  deriving DecidableEq, Repr

end MptcpEngine
