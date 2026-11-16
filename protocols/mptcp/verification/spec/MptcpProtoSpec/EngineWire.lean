import MptcpProtoSpec

/-! Wire values consumed by the v1 endpoint. The decoder also accepts v0
capability forms, so its enclosing option domain remains separate. -/

namespace MptcpEngine
open MptcpSpec

/-- RFC 8684 section 3.1: exact handshake option forms. -/
inductive Capable where
  | synV1 (version : Nat) (flags : FlagsV1)
  | synAckV1 (flags : FlagsV1) (key : UInt64)
  | ackV1 (flags : FlagsV1) (sender receiver : UInt64)
  | ackDataV1 (flags : FlagsV1) (sender receiver : UInt64) (length : UInt16)
      (checksum : Option UInt16)
  deriving DecidableEq, Repr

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

/-- RFC 8684 section 3.4.1: absent port is two zero octets in the HMAC. -/
def addressMac (own peer : UInt64) (a : AddAddr) : UInt64 :=
  u64 ((hmacSha256 (be64 own ++ be64 peer)
    ([a.addrId] ++ a.addr.bytes ++ be16 (a.port.getD 0))).drop 24)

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
