import DnsEngine.Top.Loaded.Loop

/-! # A query is refused, or fails, only for a reason

A server that answers every query with REFUSED or with SERVFAIL says nothing false about its zones, but it is of no use. The RFCs do not list
when a server may do so. They say what the two RCODEs mean (RFC 1035, section 4.1.1), and a reply that has one of them needs a reason that fits
this meaning (`ErrsForAReason`):

* REFUSED, "the name server refuses to perform the specified operation for policy reasons": the query asks for what this server does not
  give to anybody (`NotGiven`);
* SERVFAIL, "the name server was unable to process this query due to a problem with the name server": what it would say is a loop, or more
  than it has room for (`CannotSay`).

The reasons speak of what the program loaded and of the number of records that it chose for a reply, `reply_records`. No RFC has such a number.
It is a limit of Fictionet's own, so SERVFAIL is held to it exactly: the server may fail only when it owes a reply, and every reply that it
could give has more records (`Owed`). It may not fail because a reply takes more room on the way than it does in the end, or because the whole
reply to ANY is too long when one RRset of the name would do. A program whose replies all fit in that number, and whose zones have no loops,
never gets SERVFAIL from `answer`.

A query that does not decode gets neither RCODE (`Dns.Run.UndecodedReply`).

`serve` answers with SERVFAIL for these reasons too, and besides only when its buffer is too short for the reply (`ServesWhatItAnswers`).

That a query for what the server does not give is told so is said in `RefusesWhatItDoesNotGive`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded

/-- The server does not give what `qn` asks for. -/
inductive NotGiven (loads : Loads) (qn : Dns.Question) : Prop
  /-- The query asks for a copy of a zone, with AXFR or IXFR (251): "The AXFR may cause an error, such as refused" (RFC 1034, section 4.3.5). -/
  | transfer (type : qn.qtype.val = Dns.RRType.axfr ∨ qn.qtype.val = 251)
  /-- The query asks in every class at once: "responses to QCLASS=* queries can never be authoritative" (RFC 1034, section 3.7.1), and this
  server has no other answers. -/
  | everyClass (rclass : qn.qclass.val = Dns.RRClass.any)
  /-- No zone was loaded that has the name, in the class that the query asks for. -/
  | outside (none : ∀ loaded ∈ loads.zones, fin16 loaded.2.class = qn.qclass → ¬ Dns.Name.AtOrBelow qn.qname (nameOf loaded.2.origin))

/-- With room for it, `full` is a reply that the server `p` owes the query `q` that came on `on`. It meets the rules of the RFCs for a reply
(`Dns.Run.ResponderFullOk`), so it has every record that they ask for. It says nothing but what the server holds (`OnlyTells`). And it does
answer: its RCODE is NOERROR, or NXDOMAIN or YXDOMAIN, which say that there is no such name. -/
structure Owed (p : Dns.Run.Responder) (on : Dns.Transport) (q full : Dns.Message) : Prop where
  rules : Dns.Run.ResponderFullOk p q full on
  tells : OnlyTells p q full
  answers : full.rcode = Dns.Rcode.noError ∨ full.rcode = Dns.Rcode.nxDomain ∨ full.rcode = Dns.Rcode.yxDomain

/-- The records of a message, without the OPT record: that one says how the message is sent, and `reply_records` does not count it. -/
def recordsOf (m : Dns.Message) : List Dns.RR := m.answer ++ m.authority ++ m.additionalRRs

/-- The server `p`, with room for `most` records in a reply, cannot say what `q` asks for. -/
inductive CannotSay (p : Dns.Run.Responder) (most : Nat) (on : Dns.Transport) (q : Dns.Message) : Prop
  /-- "CNAME chains should be followed and CNAME loops signalled as an error" (RFC 1034, section 3.6.2). -/
  | loop (loop : LeadsIntoLoop p q)
  /-- There is a reply that it owes, and each such reply has more records than there is room for. -/
  | tooLong (some : ∃ owed, Owed p on q owed) (more : ∀ owed, Owed p on q owed → most < (recordsOf owed).length)

/-- Whatever was loaded, a reply says REFUSED or SERVFAIL only for a reason. `full` is the reply before it is cut to the size that the
transport takes, as in `AnswersFromWhatWasLoaded`. -/
def ErrsForAReason {S : Type} (server : Calls S) : Prop :=
  ∀ {limits : responder.Limits} {udp : Nat} {loads : Loads} {s : S}, Given server limits udp loads s →
  ∀ {on : responder.Transport} {query out out' : Slice U8} {ask : responder.Ask} {length : Usize} {s' : S} {q : Dns.Message},
    RustSlice query → RustSlice out → server.answer s on query out ask = ok (.Reply length, s', out') →
    Dns.decodeLenient (wireOf query.val) = .ok q →
    ∃ data full reply, Serves loads data ∧
      Allowed (authority data udp) (transportOf on) q full reply (wireOf (out'.val.take length.val)) ∧
      (reply.rcode = Dns.Rcode.refused → ∃ qn ∈ q.question, NotGiven loads qn) ∧
      (reply.rcode = Dns.Rcode.servFail → CannotSay (authority data udp) limits.reply_records.val (transportOf on) q)

/-- A program whose replies all fit, and whose zones have no loops, never gets SERVFAIL. -/
theorem ErrsForAReason.answers {S : Type} {server : Calls S} (errs : ErrsForAReason server) {limits : responder.Limits} {udp : Nat}
    {loads : Loads} {s : S} (given : Given server limits udp loads s) {on : responder.Transport} {query out out' : Slice U8}
    {ask : responder.Ask} {length : Usize} {s' : S} {q : Dns.Message} (isQuery : RustSlice query) (isOut : RustSlice out)
    (run : server.answer s on query out ask = ok (.Reply length, s', out')) (read : Dns.decodeLenient (wireOf query.val) = .ok q)
    (fits : ∀ data, Serves loads data → ∃ owed, Owed (authority data udp) (transportOf on) q owed ∧
      (recordsOf owed).length ≤ limits.reply_records.val)
    (noLoop : ∀ data, Serves loads data → ¬ LeadsIntoLoop (authority data udp) q) :
    ∃ data full reply, Serves loads data ∧
      Allowed (authority data udp) (transportOf on) q full reply (wireOf (out'.val.take length.val)) ∧ reply.rcode ≠ Dns.Rcode.servFail := by
  obtain ⟨data, full, reply, serves, allowed, -, fails⟩ := errs given isQuery isOut run read
  refine ⟨data, full, reply, serves, allowed, fun is => ?_⟩
  cases fails is with
  | loop loop => exact noLoop data serves loop
  | tooLong _ more =>
    obtain ⟨owed, isOwed, short⟩ := fits data serves
    exact absurd (more owed isOwed) (by omega)

end DnsLoaded
