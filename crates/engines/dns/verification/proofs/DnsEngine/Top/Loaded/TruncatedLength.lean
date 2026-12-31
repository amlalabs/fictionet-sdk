import DnsEngine.Top.Loaded.Returns

/-! # A truncated reply is no longer than its query

A client can put the address of another host on its queries, and the replies then go to that host. A program sends truncated replies
(`answer_truncated`) so that no client can use the server to send a host more octets than it sends itself (`TruncatesWithinTheQuery`).

What such a reply says is `TruncatesWhatItAnswers`. A server that never replies keeps the statement here, but not that one.

It is not so for every message that does not decode. A query that stops right after the TYPE of its OPT record has 3 octets of that record, and
the reply has a whole one, of 11 octets. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded

/-- The reply that `answer_truncated` gives to a query that decodes has no more octets than the query. -/
def TruncatesWithinTheQuery {S : Type} (server : Calls S) : Prop :=
  ∀ {s : S} (_ : Reached server s) {query out out' : Slice U8} {ask : responder.Ask} {length : Usize} {s' : S} {q : Dns.Message},
    RustSlice query → RustSlice out → server.answerTruncated s query out ask = ok (.Reply length, s', out') →
    Dns.decodeLenient (wireOf query.val) = .ok q → length.val ≤ query.length

end DnsLoaded
