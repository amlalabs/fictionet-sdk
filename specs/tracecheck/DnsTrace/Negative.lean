import DnsTrace.Traces.Bind
import DnsTrace.Traces.Google

/-!
# Corrupted DNS captures are rejected

Each theorem takes a capture the relations accept and changes it the way a
broken implementation would: a wrong ID, a wrong count, a wrong length, a
reply paired with another query, a reordered question, a broken TCP length
prefix. The kernel proves the relation now fails, and the clause lists show
it fails for the reason the corruption introduced.
-/

namespace DnsTrace.Negative
open Dns DnsTrace DnsTrace.Traces.Bind DnsTrace.Traces.Google

/-- Replace the octet at `i`. -/
def poke (b : Bytes) (i : Nat) (v : UInt8) : Bytes := b.set i v

/-- The untouched capture: the Go resolver's AAAA query to BIND, and BIND's
reply, both conform. -/
theorem original_query : QueryConforms bindGo01Query := by decide +kernel
theorem original_reply : UdpAnswerConforms bindGo01Query bindGo01Reply := by decide +kernel

/-- Bad ID: the reply's ID differs from the query's (RFC 1035 4.1.1). -/
theorem bad_id :
    ¬ UdpAnswerConforms bindGo01Query (poke bindGo01Reply 1 (bindGo01Reply[1]! ^^^ 1)) := by
  decide +kernel

theorem bad_id_clauses :
    udpAnswerFailures bindGo01Query (poke bindGo01Reply 1 (bindGo01Reply[1]! ^^^ 1)) =
      [.replyId] := by decide +kernel

/-- Wrong count: ANCOUNT one higher than the records present
(RFC 1035 4.1.1, 4.1.3). -/
theorem bad_count :
    ¬ UdpAnswerConforms bindGo01Query (poke bindGo01Reply 7 (bindGo01Reply[7]! + 1)) := by
  decide +kernel

/-- Wrong length: the last octet is lost. -/
theorem short_reply : ¬ UdpAnswerConforms bindGo01Query bindGo01Reply.dropLast := by
  decide +kernel

/-- Wrong length: an octet after the last record (RFC 1035 4.1). -/
theorem long_reply : ¬ UdpAnswerConforms bindGo01Query (bindGo01Reply ++ [0]) := by
  decide +kernel

theorem long_reply_clauses :
    udpAnswerFailures bindGo01Query (bindGo01Reply ++ [0]) =
      [.replyDecode .trailingOctets] := by decide +kernel

/-- A conforming reply paired with a different conforming query is not a
response to it. -/
theorem wrong_pairing : ¬ UdpAnswerConforms ggGo01Query bindGo01Reply := by decide +kernel

/-- Reordered question: QTYPE's two octets swapped in the reply, so the
echoed question differs from the query's (RFC 6891 7). -/
theorem reordered_qtype :
    ¬ UdpAnswerConforms bindGo01Query
      (poke (poke bindGo01Reply 25 bindGo01Reply[26]!) 26 bindGo01Reply[25]!) := by
  decide +kernel

theorem reordered_qtype_clauses :
    udpAnswerFailures bindGo01Query
      (poke (poke bindGo01Reply 25 bindGo01Reply[26]!) 26 bindGo01Reply[25]!) =
      [.replyQuestions] := by decide +kernel

/-- A query with QR set is not a query a stack originates. -/
theorem query_with_qr :
    ¬ QueryConforms (poke bindGo01Query 2 (bindGo01Query[2]! ||| 0x80)) := by decide +kernel

/-- A TCP stream whose length prefix claims one more octet than follows
(RFC 1035 4.2.2). The untouched stream conforms. -/
theorem original_tcp : TcpAnswersConform gg21Query gg21Reply := by decide +kernel

theorem bad_tcp_length :
    ¬ TcpAnswersConform gg21Query (poke gg21Reply 1 (gg21Reply[1]! + 1)) := by
  decide +kernel

end DnsTrace.Negative
