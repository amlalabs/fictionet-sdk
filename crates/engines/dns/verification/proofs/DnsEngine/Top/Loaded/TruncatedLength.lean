import DnsEngine.Top.Loaded.Returns

/-! # A truncated reply is no longer than its query

A client can put the address of another host on its queries, and the replies then go to that host. A program sends truncated replies
(`answer_truncated`) so that no client can use the server to send a host more octets than it sends itself (`TruncatesWithinTheQuery`).

What such a reply says is `TruncatesWhatItAnswers`. A server that never replies keeps the statement here, but not that one. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded

/-- The reply that `answer_truncated` gives has no more octets than the query, whatever the octets of the query are. -/
def TruncatesWithinTheQuery {S : Type} (server : Calls S) : Prop :=
  ∀ {s : S} (_ : Reached server s) {query out out' : Slice U8} {ask : responder.Ask} {length : Usize} {s' : S},
    RustSlice query → RustSlice out → server.answerTruncated s query out ask = ok (.Reply length, s', out') → length.val ≤ query.length

end DnsLoaded
