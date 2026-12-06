import FictionetEngineDns
import Dns.Spec.ProtoSpec

/-! # The `rfc/dns` reply relations the resolver proofs read, by name

`Dns.ResolverResponseMatches`, `Dns.TcReplyHandling` and
`Dns.UdpReplyAddressing` state their facts as one conjunction each. For each: a
structure with one named field per fact, in the spec's order, and an iff
with the spec's form (from `mk_iff`), so no resolver proof reads the spec by
position; the spec itself is unchanged. -/

namespace DnsReplyFields

/-- The facts of `Dns.ResolverResponseMatches qSrc qDst rSrc rDst q r`, by name
(RFC 5452 9.1). -/
@[mk_iff resolverMatchFields_iff]
structure ResolverMatchFields (qSrc qDst rSrc rDst : Dns.Endpoint) (q r : Dns.Message) : Prop where
  query_qr : q.header.qr = false
  reply_qr : r.header.qr = true
  src_addr : rSrc.addr = qDst.addr
  dst_addr : rDst.addr = qSrc.addr
  dst_port : rDst.port = qSrc.port
  id_eq : r.header.id = q.header.id
  questions : Dns.Pairwise₂ Dns.QuestionMatches q.question r.question

theorem resolverResponseMatches_iff {qSrc qDst rSrc rDst : Dns.Endpoint} {q r : Dns.Message} :
    Dns.ResolverResponseMatches qSrc qDst rSrc rDst q r ↔ ResolverMatchFields qSrc qDst rSrc rDst q r :=
  (resolverMatchFields_iff qSrc qDst rSrc rDst q r).symm

/-- The facts of `Dns.TcReplyHandling r replyLimit usedReply requeryLimit`, by
name (RFC 2181 9). -/
@[mk_iff tcFields_iff]
structure TcFields (r : Dns.Message) (replyLimit : Nat) (usedReply : Bool)
    (requeryLimit : Option Nat) : Prop where
  limit : replyLimit ≤ Dns.tcpMessageLimit
  requery_le : ∀ n, requeryLimit = some n → n ≤ Dns.tcpMessageLimit
  truncated : r.header.tc = true →
    usedReply = false ∧ (replyLimit < 2 ^ 16 - 1 → ∃ n, requeryLimit = some n ∧ replyLimit < n)

theorem tcReplyHandling_iff {r : Dns.Message} {replyLimit : Nat} {usedReply : Bool}
    {requeryLimit : Option Nat} :
    Dns.TcReplyHandling r replyLimit usedReply requeryLimit ↔
      TcFields r replyLimit usedReply requeryLimit :=
  (tcFields_iff r replyLimit usedReply requeryLimit).symm

/-- The facts of `Dns.UdpReplyAddressing permitted serverAddrs qSrc qDst rSrc rDst`,
by name (RFC 1035 4.2.1, RFC 1122 4.1.3.5). -/
@[mk_iff udpAddressingFields_iff]
structure UdpAddressingFields (permitted : Dns.Bytes → Prop) (serverAddrs : List Dns.Bytes)
    (qSrc qDst rSrc rDst : Dns.Endpoint) : Prop where
  dst : rDst = qSrc
  permitted_src : permitted rSrc.addr
  src : rSrc.addr = qDst.addr ∨ (¬ permitted qDst.addr ∧ rSrc.addr ∈ serverAddrs)
  port : rSrc.port = qDst.port

theorem udpReplyAddressing_iff {permitted : Dns.Bytes → Prop} {serverAddrs : List Dns.Bytes}
    {qSrc qDst rSrc rDst : Dns.Endpoint} :
    Dns.UdpReplyAddressing permitted serverAddrs qSrc qDst rSrc rDst ↔
      UdpAddressingFields permitted serverAddrs qSrc qDst rSrc rDst :=
  (udpAddressingFields_iff permitted serverAddrs qSrc qDst rSrc rDst).symm

end DnsReplyFields
