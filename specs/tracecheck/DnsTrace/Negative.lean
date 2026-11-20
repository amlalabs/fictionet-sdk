import DnsTrace.Traces.Bind
import DnsTrace.Traces.Google

/-!
# Corrupted DNS captures are rejected

Each theorem takes a capture the relations accept and changes it the way a
broken implementation would: a wrong ID, a wrong count, a wrong length, a
query with the Z bit set, a reply paired with another query, a reordered
question, a misaddressed reply, a broken TCP length prefix, a reply sent
before its query, and replies out of order. The kernel decides each relation on the result.
-/

namespace DnsTrace.Negative
open Dns DnsTrace DnsTrace.Traces.Bind DnsTrace.Traces.Google

/-- Replace the octet at `i`. -/
def poke (b : Bytes) (i : Nat) (v : UInt8) : Bytes := b.set i v

/-! ## UDP -/

/-- The untouched capture: the Go resolver's AAAA query to BIND, and BIND's
reply, conform and match. -/
theorem original_query : QueryConforms bindGo24Query := by decide +kernel
theorem original_reply : UdpAnswerConforms bindGo24Query bindGo24Reply := by decide +kernel
theorem original_match :
    UdpReplyMatches bindGo24Query bindGo24Reply bindGo24QuerySrc bindGo24QueryDst
      bindGo24ReplySrc bindGo24ReplyDst := by decide +kernel

/-- Bad ID: the reply's ID differs from the query's (RFC 1035 4.1.1). -/
theorem bad_id :
    ¬ UdpAnswerConforms bindGo24Query (poke bindGo24Reply 1 (bindGo24Reply[1]! ^^^ 1)) := by
  decide +kernel

theorem bad_id_clauses :
    udpAnswerFailures bindGo24Query (poke bindGo24Reply 1 (bindGo24Reply[1]! ^^^ 1)) =
      [.replyId] := by decide +kernel

theorem bad_id_unmatched :
    ¬ UdpReplyMatches bindGo24Query (poke bindGo24Reply 1 (bindGo24Reply[1]! ^^^ 1))
      bindGo24QuerySrc bindGo24QueryDst bindGo24ReplySrc bindGo24ReplyDst := by decide +kernel

/-- Wrong count: ANCOUNT one higher than the records present
(RFC 1035 4.1.1, 4.1.3). -/
theorem bad_count :
    ¬ UdpAnswerConforms bindGo24Query (poke bindGo24Reply 7 (bindGo24Reply[7]! + 1)) := by
  decide +kernel

/-- Wrong length: the last octet is lost. -/
theorem short_reply : ¬ UdpAnswerConforms bindGo24Query bindGo24Reply.dropLast := by
  decide +kernel

/-- Wrong length: an octet after the last record (RFC 1035 4.1). -/
theorem long_reply : ¬ UdpAnswerConforms bindGo24Query (bindGo24Reply ++ [0]) := by
  decide +kernel

theorem long_reply_clauses :
    udpAnswerFailures bindGo24Query (bindGo24Reply ++ [0]) =
      [.replyDecode .trailingOctets] := by decide +kernel

/-- A conforming reply paired with a different conforming query is not a
response to it. -/
theorem wrong_pairing : ¬ UdpAnswerConforms ggGo22Query bindGo24Reply := by decide +kernel

/-- Reordered question: QTYPE's two octets swapped in the reply, so the
echoed question differs from the query's (RFC 6891 7). -/
theorem reordered_qtype :
    ¬ UdpAnswerConforms bindGo24Query
      (poke (poke bindGo24Reply 25 bindGo24Reply[26]!) 26 bindGo24Reply[25]!) := by
  decide +kernel

theorem reordered_qtype_clauses :
    udpAnswerFailures bindGo24Query
      (poke (poke bindGo24Reply 25 bindGo24Reply[26]!) 26 bindGo24Reply[25]!) =
      [.replyQuestions] := by decide +kernel

/-- A query with QR set is not a query a stack originates. -/
theorem query_with_qr :
    ¬ QueryConforms (poke bindGo24Query 2 (bindGo24Query[2]! ||| 0x80)) := by decide +kernel

/-- A query with the Z bit (header bit 9, octet 3's 0x40) set breaks
`SenderRules` (RFC 1035 4.1.1, RFC 6895 2), and only that clause. -/
theorem query_with_z :
    ¬ QueryConforms (poke bindGo24Query 3 (bindGo24Query[3]! ||| 0x40)) := by decide +kernel

theorem query_with_z_clauses :
    queryFailures (poke bindGo24Query 3 (bindGo24Query[3]! ||| 0x40)) =
      [.querySender .z] := by decide +kernel

/-- With or without OPT, `ResponseTo` compares the question (RFC 1034 6.2.1,
RFC 5452 4.2), so a non-EDNS reply does not pass `UdpAnswerConforms` when
the query asked for another QTYPE, and the only clause it breaks is the
question. The requestor's matching rule rejects the pairing too. `bind18` is
dig's `www.tc.test A +noedns`; the query here asks for AAAA instead. -/
theorem nonEdns_other_qtype_answer :
    ¬ UdpAnswerConforms (poke bind18Query 26 28) bind18Reply := by decide +kernel

theorem nonEdns_other_qtype_clauses :
    udpAnswerFailures (poke bind18Query 26 28) bind18Reply = [.replyQuestions] := by
  decide +kernel

theorem nonEdns_other_qtype_unmatched :
    ¬ UdpReplyMatches (poke bind18Query 26 28) bind18Reply bind18QuerySrc bind18QueryDst
      bind18ReplySrc bind18ReplyDst := by decide +kernel

/-- A reply from another port than the query went to (RFC 2181 4.2). -/
theorem misaddressed :
    ¬ UdpReplyMatches bindGo24Query bindGo24Reply bindGo24QuerySrc bindGo24QueryDst
      ⟨bindGo24ReplySrc.addr, 5353⟩ bindGo24ReplyDst := by decide +kernel

/-! ## TCP -/

/-- A TCP stream whose length prefix claims one more octet than follows
(RFC 1035 4.2.2). The untouched connection conforms on the server's side. -/
theorem original_tcp : TcpServerConforms gg21Chunks := by decide +kernel

/-- The octets of a message. -/
def octets : TcpMsg → Bytes
  | .query b | .reply b => b

/-- The messages of the pipelined capture (three queries, then three
replies). -/
def pipelined : List TcpMsg := (messagesOf [] [] bindCrafted38Chunks).1

theorem pipelined_shape :
    pipelined.map (fun | .query _ => true | .reply _ => false) =
      [true, true, true, false, false, false] := by decide +kernel

def msg (i : Nat) : Bytes := octets (pipelined.getD i (.query []))

theorem bad_tcp_length :
    ¬ TcpServerConforms (gg21Chunks.map fun (d, b) =>
      (d, if d = .s2c then poke b 1 (b[1]! + 1) else b)) := by
  decide +kernel

/-- Out of order: the three replies come back third, first, second. RFC 7766
7 allows it; both sides still conform. -/
def outOfOrder : List (Dir × Bytes) :=
  [(.c2s, tcpFrame (msg 0) ++ tcpFrame (msg 1) ++ tcpFrame (msg 2)),
   (.s2c, tcpFrame (msg 5)), (.s2c, tcpFrame (msg 3)), (.s2c, tcpFrame (msg 4))]

theorem outOfOrder_client : TcpClientConforms outOfOrder := by decide +kernel
theorem outOfOrder_server : TcpServerConforms outOfOrder := by decide +kernel

/-- A reply before its query: the server answers a query not yet in flight. -/
def replyFirst : List (Dir × Bytes) :=
  [(.s2c, tcpFrame (msg 3)), (.c2s, tcpFrame (msg 0))]

theorem replyFirst_server : ¬ TcpServerConforms replyFirst := by decide +kernel

theorem replyFirst_clauses : tcpServerFailures replyFirst = [(0, .tcpUnmatched)] := by
  decide +kernel

/-- Sequential reuse is allowed (`bindCrafted36`: ID 7, its reply, ID 7);
overlapping reuse is not (`bindCrafted37`: two queries with ID 9 before any
reply, RFC 7766 6.2.1). -/
theorem sequential_reuse : TcpClientConforms bindCrafted36Chunks := by decide +kernel
theorem overlapping_reuse : ¬ TcpClientConforms bindCrafted37Chunks := by decide +kernel

end DnsTrace.Negative
