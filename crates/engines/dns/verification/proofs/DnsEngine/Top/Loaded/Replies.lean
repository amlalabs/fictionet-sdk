import DnsEngine.Top.Loaded.Returns
import DnsEngine.Top.Loaded.Stream

/-! # Which messages get a reply

The DNS has response codes for almost any query, and "a nameserver should be able to respond to any conceivable query using them" (RFC 8906,
section 1). So a server is silent only to a message that is no query (`RepliesToEveryQuery`): one that has no whole header, or one that is
itself a reply. Two servers that replied to replies would never stop.

When there is a reply that the program does not have yet, the program hears why. Its buffer is too short, and then it is told how long the
reply is. Or it asked to hear of names that the server does not have.

Whether the reply is right is said by `AnswersFromWhatWasLoaded` for a query that decodes. `TruncatesWhatItAnswers` says that
`answer_truncated` is silent for the same messages, and `KeepsEveryQuery` that `serve` leaves out no query of its stream.

That a name which is reported missing was not loaded is said of `serve`, by `KeepsEveryQuery`. It is not said of `answer`, and so open. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded

/-- How a call may end that has the buffer `out`. `again more` makes the same call with the buffer `more`, and says how that ends. -/
inductive Replied (query : Dns.Bytes) (out : Slice U8) (ask : responder.Ask) (again : Slice U8 → responder.Outcome → Prop) :
    responder.Outcome → Prop
  | dropped (none : ¬ IsQuery query) : Replied query out ask again .Dropped
  | reply {length : Usize} (isQuery : IsQuery query) (inside : length.val ≤ out.length) : Replied query out ask again (.Reply length)
  /-- The buffer is too short: the reply has `length` octets, and goes into any buffer that is as long. No message is longer than 65,535. -/
  | noRoom {length : Usize} (isQuery : IsQuery query) (short : out.length < length.val) (isMessage : length.val ≤ 65535)
      (enough : ∀ more, RustSlice more → length.val ≤ more.length → again more (.Reply length)) :
      Replied query out ask again (.NoRoom length)
  | missing {unheld : names.Name} (isQuery : IsQuery query) (asked : ask = .Missing) : Replied query out ask again (.Missing unheld)

/-- Whatever calls came before, `answer` is silent to a message only if it is no query. -/
def RepliesToEveryQuery {S : Type} (server : Calls S) : Prop :=
  ∀ {s : S}, Reached server s → ∀ {on : responder.Transport} {query out out' : Slice U8} {ask : responder.Ask} {outcome : responder.Outcome}
    {s' : S}, RustSlice query → RustSlice out → server.answer s on query out ask = ok (outcome, s', out') →
    Replied (wireOf query.val) out ask (fun more ending => ∃ s2 more', server.answer s on query more ask = ok (ending, s2, more')) outcome

end DnsLoaded
